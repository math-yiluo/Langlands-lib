import Langlands.Endoscopy.TransferFactor.SL2
import Langlands.Endoscopy.TransferFactor.DualSimpleUniqueness
import Langlands.Endoscopy.TransferFactor.ChiEmbeddingMultiplicativeProof

/-! # The comparison cocycle for elliptic endoscopy of SL₂ -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Langlands.Endoscopy.Data Langlands.Endoscopy.Data.SL2EllipticTorus
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.EllipticSL2 Multiplicative

namespace Langlands.Endoscopy.TransferFactor.SL2

private theorem rankOne_act {Γ : Type} [Group Γ] (ρ : Representation ℤ Γ ℤ) (σ : Γ) :
    (∀ n, ρ σ n = n) ∨ (∀ n, ρ σ n = -n) := by
  have hm (τ : Γ) (n : ℤ) : ρ τ n = n * ρ τ 1 := by
    simpa only [smul_eq_mul, mul_one] using map_smul (ρ τ) n (1 : ℤ)
  have he : ρ σ 1 * ρ σ⁻¹ 1 = 1 := by
    rw [← hm, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one ρ, Module.End.one_apply]
  have hu : IsUnit (ρ σ 1) := ⟨⟨_, _, he, (mul_comm _ _).trans he⟩, rfl⟩
  obtain ⟨u, hu⟩ := hu
  rcases Int.units_eq_one_or u with h | h
  · left; intro n; rw [hm, ← hu, h]; simp
  · right; intro n; rw [hm, ← hu, h]; simp

/-- A simultaneous action on both rank-one lattices preserves every root pairing. -/
theorem rankOne_galois {Γ I : Type} [Group Γ] (ρ : Representation ℤ Γ ℤ)
    (P : RootPairing I ℤ ℤ ℤ) : IsGaloisRootPairing ρ ρ P := by
  constructor
  · intro σ a b
    rcases rankOne_act ρ σ with h | h <;> simp [h]
  · intro σ i
    rcases rankOne_act ρ σ with h | h
    · exact ⟨i, h _, h _⟩
    · refine ⟨P.reflectionPerm i i, ?_, ?_⟩
      · rw [h, P.root_reflectionPerm, P.reflection_apply_self]
      · rw [h, P.coroot_reflectionPerm, P.coreflection_apply_self]

private theorem opposite (P : RootPairing Bool ℤ ℤ ℤ) {a b : Bool} (h : a ≠ b) :
    P.root a = -P.root b := by
  have e : P.root (P.reflectionPerm b b) = -P.root b := by
    rw [P.root_reflectionPerm, P.reflection_apply_self]
  have hn : P.reflectionPerm b b ≠ b := by
    intro he
    rw [he] at e
    have := P.ne_zero b
    omega
  have ha : P.reflectionPerm b b = a := by
    revert hn
    generalize P.reflectionPerm b b = c
    cases a <;> cases b <;> cases c <;> simp_all
  rwa [ha] at e

private theorem reduced (P : RootPairing Bool ℤ ℤ ℤ) : P.IsReduced :=
  P.isReduced_iff'.mpr fun _ _ h _ => opposite P h

private theorem base_subsingleton {P : RootPairing Bool ℤ ℤ ℤ} (b : P.Base) :
    Subsingleton b.support := by
  constructor
  intro a c
  apply Subtype.ext
  exact of_not_not fun h => b.root_ne_neg_of_ne a.2 c.2 h (opposite P h)

variable {F : Type} [Field F] {d : F} [Fact (¬ IsSquare d)]
  {W : Type} [Group W] [TopologicalSpace W] (C : Choice d W)

/-- The ambient matrix part determined by a putative comparison with the endoscopic section. -/
def ambientPart (c : W → Dual) (w : W) : ComplexGL 3 := (j (c w))⁻¹ * sectionH C w

private theorem toral_part {grp : Subgroup (ComplexGL 3 × W)} {cH : W → ComplexGL 3}
    (h : IsChiEmbedding grp C.PH C.bH C.ρ C.ρ C.q C.weilChi j xH (sectionH C) cH) (w : W) :
    cH w = sectionH C w ∧ ∀ t, sectionH C w * j t * (sectionH C w)⁻¹ =
      j (dualAct C.q C.ρ w t) := by
  obtain ⟨_, Λ, S, v₀, v₁, hΛ, hemb⟩ := h
  have he : pairingRootFinset C.PH = ∅ := by simp [pairingRootFinset]
  have hΛe : Λ = ∅ := Finset.Subset.antisymm (he ▸ hΛ.subset) (Finset.empty_subset _)
  obtain ⟨r, m, ⟨⟨l, ms, _, _, hl, hm⟩, ht⟩, e⟩ := hemb w
  have hme : m = 1 := by
    cases l with
    | nil => cases hl; exact hm
    | cons i _ => exact i.val.elim
  constructor
  · simp [e, hme, he, hΛe, chiCochain, gaugeSign]
  · intro t
    simpa only [dualAct, hme, inv_one, one_mul, mul_one] using ht t

private theorem section_nontrivial (hj : Function.Injective j) {w : W} (hw : w ∉ C.q.ker) :
    ¬ ∀ t, sectionH C w * j t * (sectionH C w)⁻¹ = j t := by
  intro h
  let a := Units.mk0 (2 : ℂ) (by norm_num)
  let t := zpowersHom ℂˣ a
  have e := h t
  rw [sectionH, weylHom_apply, ite_eq_right hw] at e
  change weyl * torus (t (ofAdd 1)) * weyl⁻¹ = _ at e
  rw [weyl_conj_torus] at e
  have ht : t⁻¹ = t := hj e
  have he := DFunLike.congr_fun ht (ofAdd 1)
  change (a ^ (1 : ℤ))⁻¹ = a ^ (1 : ℤ) at he
  rw [zpow_one] at he
  have h2 := congrArg Units.val he
  rw [Units.val_inv_eq_inv_val] at h2
  norm_num [a] at h2

private theorem lifts {grp grpH : Subgroup (ComplexGL 3 × W)} {cG cH : W → ComplexGL 3}
    (hs : IsDualSplitting grp C.P C.b j C.x 1)
    (hG : IsChiEmbedding grp C.P C.b C.ρ C.ρ C.q C.weilChi j C.x 1 cG)
    (hH : IsChiEmbedding grpH C.PH C.bH C.ρ C.ρ C.q C.weilChi j xH (sectionH C) cH) :
    DualTits.SimpleLifts grp C.b j C.x := by
  have hr := base_subsingleton C.b
  apply DualTits.simpleLifts_of_subsingleton hs hr
  intro a ha
  obtain ⟨w, hw, -⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp C.index
  obtain ⟨_, _, _, _, _, _, emb⟩ := hG
  obtain ⟨_, m, ⟨⟨l, ms, _, _, hl, hm⟩, ht⟩, -⟩ := emb w
  cases l with
  | nil =>
    cases hl
    have he : m = 1 := hm
    exfalso
    apply section_nontrivial C hs.injective hw
    intro t
    rw [(toral_part C hH w).2]
    simpa only [dualAct, he, Pi.one_apply, inv_one, one_mul, mul_one] using (ht t).symm
  | cons i l =>
    obtain ⟨m₀, _, h₀, _, _⟩ := List.forall₂_cons_left_iff.mp hl
    rw [hr.elim i ⟨a, ha⟩] at h₀
    exact ⟨m₀, h₀⟩

variable [IsTopologicalGroup W]

/-- In the comparison equation both matrix parts are forced. -/
theorem comparison_iff (c : W → Dual) :
    IsDeltaIIITwoCocycle (D C) C.P C.b C.PH C.bH C.ρ C.ρ C.q C.weilChi j C.x xH
      1 (sectionH C) c ↔
      IsDualSplitting (lgroup W).untwisted.group C.P C.b j C.x 1 ∧
      IsDualSplitting (D C).group C.PH C.bH j xH (sectionH C) ∧
      IsChiEmbedding (lgroup W).untwisted.group C.P C.b C.ρ C.ρ C.q C.weilChi j C.x 1
        (ambientPart C c) ∧
      IsChiEmbedding (D C).group C.PH C.bH C.ρ C.ρ C.q C.weilChi j xH (sectionH C)
        (sectionH C) := by
  constructor
  · rintro ⟨hs, hsH, cG, cH, hG, hH, he⟩
    have eh : cH = sectionH C := funext fun w => (toral_part C hH w).1
    have eg : ambientPart C c = cG := by
      funext w
      erw [ambientPart, ← eh, he, inv_mul_cancel_left]
    subst cH
    subst cG
    exact ⟨hs, hsH, hG, hH⟩
  · rintro ⟨hs, hsH, hG, hH⟩
    refine ⟨hs, hsH, _, _, hG, hH, ?_⟩
    intro w
    change sectionH C w = j (c w) * ((j (c w))⁻¹ * sectionH C w)
    rw [mul_inv_cancel_left]

/-- The comparison equation recovers the ambient χ-data embedding as a homomorphism. -/
def ambientPartHom (c : W → Dual)
    (h : IsDeltaIIITwoCocycle (D C) C.P C.b C.PH C.bH C.ρ C.ρ C.q C.weilChi j C.x xH
      1 (sectionH C) c) : W →* ComplexGL 3 :=
  MonoidHom.mk' (ambientPart C c) (by
    obtain ⟨hs, _, hG, hH⟩ := (comparison_iff C c).mp h
    let : C.P.IsReduced := reduced C.P
    exact chiEmbeddingMultiplicative _ C.P C.b C.ρ C.ρ C.q C.weilChi j C.x 1
      (rankOne_galois C.ρ C.P) hs (lifts C hs hG hH) _ hG)

/-- Every LS comparison for the elliptic datum is a dual cocycle. -/
theorem cocycleLaw : CocycleLaw C := by
  intro c h w v
  have he := map_mul (ambientPartHom C c h) w v
  change ambientPart C c (w * v) = ambientPart C c w * ambientPart C c v at he
  obtain ⟨hs, _, _, _, _, hH, -⟩ := h
  have ha := (toral_part C hH w).2 (c v)
  have hm : sectionH C (w * v) = sectionH C w * sectionH C v := map_mul (weylHom _ _) _ _
  unfold ambientPart at he
  rw [hm] at he
  apply hs.injective
  change j (c (w * v)) = j (c w * dualAct C.q C.ρ w (c v))
  rw [mul_comm (c w), map_mul, ← ha]
  calc j (c (w * v)) = (sectionH C w * sectionH C v) *
        ((j (c (w * v)))⁻¹ * (sectionH C w * sectionH C v))⁻¹ := by group
    _ = _ := by rw [he]; group

end Langlands.Endoscopy.TransferFactor.SL2
