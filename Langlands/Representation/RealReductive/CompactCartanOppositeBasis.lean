import Langlands.Representation.RealReductive.ZuckermanSignatureCriterion
import Langlands.Representation.RealReductive.CompactCartanQuotientRootBasis
import Langlands.Representation.RealReductive.CompactCartanKWeightBasis
import Langlands.Representation.RealReductive.CompactCartanShiftCasimir

/-! # Conjugate pairs of compact Cartan root vectors -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Archimedean HarishChandraPair Zuckerman Module
open Langlands.Algebra.HarishChandra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem replace_weight_basis {I J H V : Type*} [Fintype I] [Fintype J]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : H → Module.End ℂ V) (b : Basis J ℂ V) (v : I → V)
    (β : J → H →ₗ[ℂ] ℂ) (α : I → H →ₗ[ℂ] ℂ)
    (hb : ∀ j X, T X (b j) = β j X • b j) (hv : ∀ i X, T X (v i) = α i X • v i)
    (hn : ∀ i, v i ≠ 0) (hβ : Function.Injective β) (hα : Function.Injective α)
    (hr : Set.range α = Set.range β) : ∃ c : Basis I ℂ V, ∀ i, c i = v i := by
  classical
  have hc : Fintype.card I = finrank ℂ V := by
    rw [finrank_eq_card_basis b]
    exact Fintype.card_congr ((Equiv.ofInjective α hα).trans
      ((Equiv.subtypeEquivRight (fun x => Set.ext_iff.mp hr x)).trans (Equiv.ofInjective β hβ).symm))
  have he (i : I) (j : J) (h : b.coord j (v i) ≠ 0) : α i = β j := by
    apply LinearMap.ext
    intro X
    have he : (b.coord j).comp (T X) = β j X • b.coord j := by
      apply b.ext
      intro k
      by_cases hk : k = j
      · subst k; rw [LinearMap.comp_apply, hb, map_smul, LinearMap.smul_apply]
      simp [hb, hk]
    have e := LinearMap.congr_fun he (v i)
    rw [LinearMap.comp_apply, hv, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at e
    exact mul_right_cancel₀ h e
  have hi : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro f h i
    obtain ⟨j, hj⟩ : ∃ j, b.coord j (v i) ≠ 0 := by
      by_contra! hzero
      apply hn i
      rw [← b.sum_repr (v i)]
      exact Finset.sum_eq_zero fun j _ => by rw [← b.coord_apply, hzero, zero_smul]
    have e := congrArg (b.coord j) h
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at e
    · rw [map_smul, smul_eq_mul] at e
      exact (mul_eq_zero.mp e).resolve_right hj
    · intro k _ hk
      have hz : b.coord j (v k) = 0 := Classical.byContradiction fun h' =>
        hk (hα ((he k j h').trans (he i j hj).symm))
      rw [map_smul, hz, smul_zero]
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' v hi hc, fun i => by simp⟩

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan 𝔱)
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hd : R.IsPositiveSystem 𝔱 Δ)

local notation "K" => R.kAlgebra
local notation "W" => 𝔱 →ₗ[ℝ] ℂ
local notation "t" => R.complexCartanInK ht
local notation "e" => R.compactWeightEquiv ht
local notation "C" => R.compactPositiveRootsFinset ht hd

open private complexCartanMap complexCartanEquiv from
  Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter

theorem compactConj_mem_complexCartanInK (Y : K) (hY : Y ∈ t) : compactConj R Y ∈ t := by
  obtain ⟨Z, rfl⟩ := hY
  have h : R.complexLieConj Z ∈ R.complexCartanSubalgebra 𝔱 := by
    obtain ⟨z, rfl⟩ := (complexCartanEquiv R 𝔱).surjective Z
    change R.complexLieConj (complexCartanMap R 𝔱 z) ∈ R.complexCartanSubalgebra 𝔱
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => rw [map_add, map_add]; exact LieSubalgebra.add_mem _ hz hw
    | tmul c X =>
      change R.complexLieConj (c ⊗ₜ[ℝ] (X : R.lieAlgebra)) ∈ R.complexCartanSubalgebra 𝔱
      rw [complexLieConj_tmul]
      exact ⟨(starRingEnd ℂ) c ⊗ₜ[ℝ] X, rfl⟩
  exact ⟨⟨_, h⟩, rfl⟩

theorem exists_complexCartanInK_weightBasis [ConnectedSpace G]
    (F : ModuleRep.{v,u,u} R.compactPair) [FiniteDimensional ℂ F.Space] :
    ∃ (k : ℕ) (u : Basis (Fin k) ℂ F.Space) (γ : Fin k → t →ₗ[ℂ] ℂ),
      ∀ j (X : t), F.lieAction (X : K) (u j) = γ j X • u j := by
  have hF : R.IsKTypeDifferential F.groupAction F.lieAction :=
    ⟨F.isGKModule.2.1, F.isGKModule.2.2.1⟩
  obtain ⟨J, _, b, β, hb⟩ := hF.exists_cartan_weightBasis ht
  let r := Fintype.equivFin J
  refine ⟨_, b.reindex r, fun j => e (β (r.symm j)), ?_⟩
  intro j X
  rw [Basis.reindex_apply]
  have h := hb (r.symm j)
  rw [← R.compactWeightEquiv_weightSpace, mem_lieHomWeightSpace] at h
  exact h X

private theorem compact_root_enumeration :
    let a : C ⊕ C → W := Sum.elim Subtype.val (fun i => -i.val)
    Function.Injective a ∧ Set.range a = {α | R.IsCompactRoot 𝔱 α} := by
  obtain ⟨X₀, hr, hΔ⟩ := id hd
  have hc (i : C) := (R.mem_compactPositiveRootsFinset ht hd).mp i.property
  have hpos (i : C) : 0 < (i.val X₀).im := by
    have h := (hc i).1
    have h : i.val ∈ R.positiveRootsOf 𝔱 X₀ := Set.ext_iff.mp hΔ _ |>.mp h
    exact h.2
  have hne (i j : C) : i.val ≠ -j.val := by
    intro h
    have hp := hpos i
    rw [h, LinearMap.neg_apply, Complex.neg_im] at hp
    linarith [hpos j]
  constructor
  · rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hne i j h).elim
    · exact (hne j i h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (neg_injective h))
  ext α
  constructor
  · rintro ⟨i | i, rfl⟩
    · exact (hc i).2
    exact (R.isCompactRoot_neg_iff ht _).mpr (hc i).2
  intro hα
  change R.IsCompactRoot 𝔱 α at hα
  have him := (compactCartanRootNegation R 𝔱 ht α hα.1).1 X₀
  have hi : (α X₀).im ≠ 0 := fun h => hr α hα.1 (Complex.ext him h)
  rcases lt_or_gt_of_ne hi with h | h
  · have hn := (R.isCompactRoot_neg_iff ht α).mpr hα
    have hm : -α ∈ C := by
      apply (R.mem_compactPositiveRootsFinset ht hd).mpr
      refine ⟨?_, hn⟩
      rw [hΔ]
      exact ⟨hn.1, by simpa using h⟩
    exact ⟨.inr ⟨-α, hm⟩, neg_neg α⟩
  · have hm : α ∈ C := (R.mem_compactPositiveRootsFinset ht hd).mpr
      ⟨by rw [hΔ]; exact ⟨hα.1, h⟩, hα⟩
    exact ⟨.inl ⟨α, hm⟩, rfl⟩

private theorem root_quotient_ne {α : W} (ha : α ≠ 0) {Y : K}
    (hy : (Y : R.complexLieAlgebra) ∈ R.rootSpace 𝔱 α) (hn : Y ≠ 0) :
    (t).toSubmodule.mkQ Y ≠ 0 := by
  intro h
  have hY : Y ∈ t := (Submodule.Quotient.mk_eq_zero (t).toSubmodule).mp h
  let : IsLieAbelian (t) :=
    (lie_abelian_iff_equiv_lie_abelian (R.complexCartanInKEquiv ht)).mp
      (R.isLieAbelian_complexCartan ht.1)
  apply ha
  apply LinearMap.ext
  intro X
  have he := R.lie_kAlgebra_eq_complexCartanForm ht hy (R.complexCartanOne X)
  have hz : ⁅(R.complexCartanInKEquiv ht (R.complexCartanOne X) : K), Y⁆ = 0 :=
    congrArg Subtype.val (trivial_lie_zero t t (R.complexCartanInKEquiv ht (R.complexCartanOne X))
      (⟨Y, hY⟩ : t))
  rw [hz, R.complexCartanForm_one] at he
  exact (smul_eq_zero.mp he.symm).resolve_right hn

/-- The compact positive roots index pairs of opposite weights for the compact
Lie algebra modulo the complexified Cartan. -/
theorem exists_compactCartanOppositeBasis :
    ∃ D : OppositeBasis (t) (compactConj R) (C), ∀ i, D.α i = e i.val := by
  classical
  let a : C ⊕ C → W := Sum.elim Subtype.val (fun i => -i.val)
  have ha : Function.Injective a ∧ Set.range a = {α | R.IsCompactRoot 𝔱 α} :=
    R.compact_root_enumeration ht hd
  have hc (i : C) := ((R.mem_compactPositiveRootsFinset ht hd).mp i.property).2
  have hvec (i : C) : ∃ X : K, (X : R.complexLieAlgebra) ∈ R.rootSpace 𝔱 i.val ∧ X ≠ 0 := by
    obtain ⟨X, hx, hn⟩ := (Submodule.ne_bot_iff _).mp (hc i).1.2
    exact ⟨⟨X, (hc i).2 hx⟩, hx, fun h => hn (congrArg Subtype.val h)⟩
  choose X hX hn using hvec
  let Z : C ⊕ C → K := Sum.elim X (fun i => compactConj R (X i))
  have hz (i : C ⊕ C) : (Z i : R.complexLieAlgebra) ∈ R.rootSpace 𝔱 (a i) := by
    cases i with
    | inl i => exact hX i
    | inr i =>
      exact complexLieConj_mem_cartanRootSpace_neg (R := R) (𝔥 := 𝔱)
        (compactCartanRootNegation R 𝔱 ht i.val (hc i).1).1 (hX i)
  have hw (i : C ⊕ C) (H : t) : ⁅(H : K), Z i⁆ = e (a i) H • Z i := by
    obtain ⟨Y, rfl⟩ := (R.complexCartanInKEquiv ht).surjective H
    exact (R.lie_kAlgebra_eq_complexCartanForm ht (hz i) Y).trans
      (congrArg (fun c : ℂ => c • Z i) (R.compactWeightEquiv_apply ht (a i) Y).symm)
  have hne (i : C ⊕ C) : (t).toSubmodule.mkQ (Z i) ≠ 0 := by
    have hα : R.IsCompactRoot 𝔱 (a i) := (Set.ext_iff.mp ha.2 _).mp ⟨i, rfl⟩
    apply R.root_quotient_ne ht hα.1.1 (hz i)
    cases i with
    | inl i => exact hn i
    | inr i =>
      change compactConj R (X i) ≠ 0
      exact fun he => hn i (by simpa using congrArg (compactConj R) he)
  obtain ⟨X₀, hr, -⟩ := id hd
  obtain ⟨k, b, β, hβ, hb, hwb⟩ := R.exists_compactQuotientRootBasis ht X₀ hr
  have he : Set.range ((e) ∘ a) = Set.range ((e) ∘ β) := by
    rw [Set.range_comp, Set.range_comp, ha.2, hb]
  obtain ⟨c, hc'⟩ := replace_weight_basis (quotientAd t) b (fun i => (t).toSubmodule.mkQ (Z i))
    ((e) ∘ β) ((e) ∘ a) hwb (fun i H => by rw [quotientAd_mkQ, hw, map_smul]; rfl)
    hne ((e).injective.comp hβ) ((e).injective.comp ha.1) he
  refine ⟨{ vec := Z, α := fun i => e i.val, basis := c, lift := fun i => (hc' i).symm,
            weight := ?_, nonzero := ?_, swap_left := fun _ => rfl,
            swap_right := fun i => compactConj_involutive (X i) }, fun _ => rfl⟩
  · rintro (i | i) H
    · exact hw (.inl i) H
    simpa [CochainFamily.oppositeWeights, a] using hw (.inr i) H
  · intro i
    exact (map_ne_zero_iff _ (e).injective).mpr (hc i).1.1

/-- A choice of opposite weight lifts with the positive member first. -/
def compactCartanOppositeBasis : OppositeBasis (t) (compactConj R) (C) :=
  (R.exists_compactCartanOppositeBasis ht hd).choose

@[simp] theorem compactCartanOppositeBasis_weight (i : C) :
    (R.compactCartanOppositeBasis ht hd).α i = e i.val :=
  (R.exists_compactCartanOppositeBasis ht hd).choose_spec i

end Langlands.RealReductive.RealReductiveGroup
