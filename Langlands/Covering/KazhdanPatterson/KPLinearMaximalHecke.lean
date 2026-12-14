import Langlands.Representation.Unramified.TopHeckeOperator
import Langlands.Representation.Unramified.PrincipalSeriesHecke
import Langlands.Group.GL.CartanProof

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000

namespace Langlands.KazhdanPatterson

open Langlands.Correspondence Langlands.Unramified Langlands.GeneralLinear.Iwasawa
open MinusculeCosets
open scoped InnerProductSpace commutatorElement

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem equal_of_average {ι : Type} [Fintype ι] (u : ι → E) (w : E)
    (hn : ∀ i, ‖u i‖ = ‖w‖) (h : ∑ i, u i = Fintype.card ι • w) (i : ι) : u i = w := by
  have hs : ∑ j, ‖u j - w‖ ^ 2 = 0 := by
    let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
    simp_rw [norm_sub_sq_real, hn]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← sum_inner, h, ← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left]
    simp [nsmul_eq_mul]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hs i (Finset.mem_univ _))))

private theorem card_first (Λ : Type) [Fintype Λ] [Fintype (CosetIndex Λ 2 1)] :
    Fintype.card (CosetIndex Λ 2 1) = Fintype.card Λ + 1 := by
  classical
  have hc : Fintype.card (CosetIndex Λ 2 1) =
      ∑ S : {S : Finset (Fin 2) // S.card = 1}, Fintype.card (RadicalPairs S.1 → Λ) := by
    convert Fintype.card_sigma (α := fun S : {S : Finset (Fin 2) // S.card = 1} =>
      RadicalPairs S.1 → Λ)
  let a : {S : Finset (Fin 2) // S.card = 1} := ⟨{0}, rfl⟩
  let b : {S : Finset (Fin 2) // S.card = 1} := ⟨{1}, rfl⟩
  have he : (Finset.univ : Finset {S : Finset (Fin 2) // S.card = 1}) = {a,b} := by decide +revert
  rw [hc, he, Finset.sum_pair (show a ≠ b by decide +revert)]
  have ha : Fintype.card (RadicalPairs a.val) = 1 := by decide +revert
  have hb : Fintype.card (RadicalPairs b.val) = 0 := by decide +revert
  simp only [Fintype.card_fun, ha, hb, pow_one, pow_zero]

section Line
variable {G : Type} [Group G] (ρ : Representation ℂ G E) (x : E)

/-- The subgroup acting by nonzero scalars on the given vector. -/
def kpLineStabilizer : Subgroup G where
  carrier := {g | ∃ c : ℂˣ, ρ g x = (c : ℂ) • x}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨d * c, by rw [map_mul, Module.End.mul_apply, hd, map_smul, hc, smul_smul, Units.val_mul]⟩
  inv_mem' := by
    rintro a ⟨c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    have he := congrArg (ρ a⁻¹) hc
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, map_smul] at he
    rw [Units.val_inv_eq_inv_val]
    exact ((inv_smul_eq_iff₀ c.ne_zero).mpr he).symm

theorem kpLineStabilizer_commutator (a b : G) (ha : a ∈ kpLineStabilizer ρ x)
    (hb : b ∈ kpLineStabilizer ρ x) : ρ ⁅a,b⁆ x = x := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  have hf : ρ (a⁻¹ * b⁻¹) x = ρ (b⁻¹ * a⁻¹) x := by
    obtain ⟨e, he⟩ := (kpLineStabilizer ρ x).inv_mem (show a ∈ kpLineStabilizer ρ x from ⟨c, hc⟩)
    obtain ⟨f, hf⟩ := (kpLineStabilizer ρ x).inv_mem (show b ∈ kpLineStabilizer ρ x from ⟨d, hd⟩)
    simp only [map_mul, Module.End.mul_apply, he, hf, map_smul, smul_smul, mul_comm]
  rw [commutatorElement_def, mul_assoc (a * b), map_mul, Module.End.mul_apply, hf,
    ← Module.End.mul_apply, ← map_mul, ← mul_inv_rev, mul_inv_cancel, map_one, Module.End.one_apply]

end Line

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)
set_option hygiene false in
local notation "G₂" => GeneralLinear (1 + 1) F.Carrier
set_option hygiene false in
local notation "π₀" => F.canonicalTopologicalData.uniformizerUnit
set_option hygiene false in
local notation "q" => F.canonicalTopologicalData.residueCardinality
set_option hygiene false in
local notation "κ" => F.canonicalTopologicalData.ResidueField

private theorem torus_factor (l : Fin (1+1) → ℤ) :
    torus π₀ l = standardDiagonal F 1 1 ^ (l 0 - l 1) * standardDiagonal F 1 2 ^ l 1 := by
  unfold standardDiagonal torus
  rw [← map_zpow, ← map_zpow, ← map_mul]
  congr 1
  funext j
  fin_cases j
  · change π₀ ^ l 0 = π₀ ^ (l 0 - l 1) * π₀ ^ l 1
    rw [← zpow_add, sub_add_cancel]
  · change π₀ ^ l 1 = (1 : F.Carrierˣ) ^ (l 0 - l 1) * π₀ ^ l 1
    rw [one_zpow, one_mul]

variable (ρ : Representation ℂ G₂ E) (hρ : IsSmooth ρ)
  (hn : ∀ g x, ‖ρ g x‖ = ‖x‖) (x : fixedVectors ρ (sphericalSubgroup F 1))
set_option hygiene false in
local notation "T" => PairedHecke.corner F ρ hρ

include hn in
private theorem first_diagonal {c : ℂ} (hc : ‖c‖ = 1)
    (he : T (standardHeckeElement F 1 1) x = (((q : ℂ) + 1) * c) • x) :
    standardDiagonal F 1 1 ∈ kpLineStabilizer ρ x.val := by
  let r : CosetIndex κ 2 1 → G₂ := labelledRep π₀ (residueLift F)
  have hs : ∑ i, ρ (r i) x.val = Fintype.card (CosetIndex κ 2 1) • (c • x.val) := by
    have h := standardHecke_cornerAction_eq_sum F ρ hρ 1 x
    refine h.symm.trans ?_
    change (T (standardHeckeElement F 1 1) x).val = _
    have hq : Fintype.card κ = q := Nat.card_eq_fintype_card.symm
    rw [he, card_first, hq, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_add, Nat.cast_one]
    rfl
  let i : CosetIndex κ 2 1 := ⟨⟨{0}, rfl⟩, fun _ => 0⟩
  have hi := equal_of_average (fun j => ρ (r j) x.val) (c • x.val)
    (fun j => by rw [hn, norm_smul, hc, one_mul]) hs i
  obtain ⟨k, hk, l, hl, hr⟩ := labelledRep_mem_doubleCoset (ϖ := π₀)
    (residueLift_mem F) (card_initialSegment 1 1) i
  rw [← standardDiagonal_eq_subsetTorus] at hr
  change ρ (labelledRep π₀ (residueLift F) i) x.val = _ at hi
  rw [hr, map_mul, Module.End.mul_apply, show ρ l x.val = x.val from x.property ⟨l,hl⟩,
    map_mul, Module.End.mul_apply] at hi
  have ht := congrArg (ρ k⁻¹) hi
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
    map_smul, show ρ k⁻¹ x.val = x.val from x.property ⟨k⁻¹, (sphericalSubgroup F 1).inv_mem hk⟩] at ht
  exact ⟨Units.mk0 c (norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)), ht⟩

include hn in
/-- A nonzero simultaneous spherical eigenvector whose first Hecke eigenvalue has maximal
modulus spans a line invariant under the entire local general linear group of rank two. -/
theorem kpLineStabilizer_of_maximalHecke (hx : x ≠ 0) {c d : ℂ} (hc : ‖c‖ = 1)
    (he : T (standardHeckeElement F 1 1) x = (((q : ℂ) + 1) * c) • x)
    (ht : T (standardHeckeElement F 1 2) x = d • x) (g : G₂) :
    g ∈ kpLineStabilizer ρ x.val := by
  let S := kpLineStabilizer ρ x.val
  have h₁ := first_diagonal F ρ hρ hn x hc he
  have h₂ : standardDiagonal F 1 2 ∈ S := by
    have ha : ρ (standardDiagonal F 1 2) x.val = d • x.val :=
      (standardHecke_cornerAction_last F ρ hρ x).symm.trans (congrArg Subtype.val ht)
    have hd : d ≠ 0 := by
      intro hd
      have hh := hn (standardDiagonal F 1 2) x.val
      rw [ha, hd, zero_smul, norm_zero] at hh
      exact hx (Subtype.ext (norm_eq_zero.mp hh.symm))
    exact ⟨Units.mk0 d hd, ha⟩
  obtain ⟨l, ⟨_, k, hk, k', hk', hg⟩, _⟩ := GeneralLinear.Cartan.cartanDecomposition _ _ _ _
    (uniformizerUnit_isUniformizingElement F) _ g
  have hK : sphericalSubgroup F 1 ≤ S := fun k hk => ⟨1, by
    rw [Units.val_one, one_smul]; exact x.property ⟨k, hk⟩⟩
  rw [hg, torus_factor]
  exact S.mul_mem (S.mul_mem (hK hk) (S.mul_mem (S.zpow_mem h₁ _) (S.zpow_mem h₂ _))) (hK hk')

end Langlands.KazhdanPatterson
