import Langlands.Representation.RealReductive.Bridge.ClozelNoncompactCohomologyStatement
import Langlands.Representation.Archimedean.RelativeCohomologyRestriction
import Langlands.Shimura.Unitary.HarrisUnitaryFactorCohomology
import Langlands.Shimura.Unitary.HarrisUnitaryTangentWeights
import Langlands.Shimura.Unitary.HarrisUnitarySmoothDifferential

/-! # Transport of noncompact cohomology and comparison of the degree bounds -/

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Module
open scoped Classical TensorProduct

set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem clozelTangentRank {n : ℕ} (hn : 1 ≤ n) :
    finrank ℂ (HarrisUnitaryLieAlgebra n Unit ⧸ (harrisUnitaryKAlgebra n Unit ()).toSubmodule) =
      2 * (n - 1) := by
  rcases hn.eq_or_lt with h | h
  · subst n
    have ht : (harrisUnitaryKAlgebra 1 Unit ()).toSubmodule = ⊤ := by
      apply top_unique
      intro X _
      change X.matrices () * signatureMatrix 1 (1 - 1) = signatureMatrix 1 (1 - 1) * X.matrices ()
      ext i j
      simp [signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [ht, finrank_zero_of_subsingleton]
  · have hb := finrank_eq_card_basis (harrisUnitaryTangentBasis () h)
    simp only [Fintype.card_sum, Fintype.card_fin] at hb
    rw [two_mul]
    exact hb

private theorem clozelHorizontalZero
    {L V : Type*} [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
    [AddCommGroup V] [Module ℂ V] (k : Submodule ℂ L) {q : ℕ}
    (f : L [⋀^Fin q]→ₗ[ℂ] V)
    (hhor : ∀ (x : Fin q → L) (i : Fin q), x i ∈ k → f x = 0)
    (hdeg : finrank ℂ (L ⧸ k) < q) : f = 0 := by
  obtain ⟨p, hp⟩ := Submodule.exists_isCompl k
  let b := Module.finBasis ℂ p
  have hdim : finrank ℂ p < q := by
    rw [← (Submodule.quotientEquivOfIsCompl k p hp).finrank_eq]
    exact hdeg
  have hrestrict : f.compLinearMap p.subtype = 0 := by
    apply b.ext_alternating
    intro j hj
    have hcard := Fintype.card_le_of_injective j hj
    simp only [Fintype.card_fin] at hcard
    exact (Nat.not_lt_of_ge hcard hdim).elim
  ext x
  let xk : Fin q → L := fun i => k.projection p hp (x i)
  let xp : Fin q → p := fun i => p.projectionOnto k hp.symm (x i)
  let y : Fin q → L := fun i => xp i
  have hx : xk + y = x := funext fun i => Submodule.projection_add_projection_eq_self hp (x i)
  have hy : f y = 0 := by
    change f.compLinearMap p.subtype xp = 0
    rw [hrestrict, zero_apply]
  change f x = 0
  rw [← hx, f.map_add_univ]
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi⟩ := hs
    apply hhor _ i
    rw [Finset.piecewise_eq_of_mem _ _ _ hi]
    exact (k.projectionOnto p hp (x i)).property
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.piecewise_empty]
    exact hy

private theorem clozelCohomologyZero {n : ℕ} (hn : 1 ≤ n)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (α : Representation ℂ (harrisUnitaryK n Unit ()) V)
    (π : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ V)
    {q : ℕ} (hq : 2 * (n - 1) < q) :
    Subsingleton ((harrisUnitaryPair n Unit ()).cohomology α π q) := by
  let Q := harrisUnitaryPair n Unit ()
  have hz (z : Q.cochains α π q) : z.val = 0 :=
    clozelHorizontalZero Q.kAlgebra.toSubmodule z.val
      (fun v i hi => z.property.1.1 v i hi) ((clozelTangentRank hn).trans_lt hq)
  let : Subsingleton (Q.cochains α π q) :=
    ⟨fun x y => Subtype.ext ((hz x).trans (hz y).symm)⟩
  let : Subsingleton (Q.cocycles α π q) :=
    (Submodule.inclusion_injective (show Q.cocycles α π q ≤ Q.cochains α π q from
      inf_le_left)).subsingleton
  change Subsingleton (Q.cohomology α π q)
  infer_instance

set_option maxHeartbeats 800000 in
/-- The matrix isomorphisms transport the relative cohomology, and degrees
above the dimension of the tangent quotient contribute zero. -/
theorem clozelNoncompactCohomology : ClozelNoncompactCohomologyStatement := by
  intro n hn R Q eK eL hK hAd P W _ _ ξK ξ V F _ _ _ _ κV dV κF dF v f hvK hvL hfK hfL
  let p : R.harishChandraPair.RelativePairHom Q := {
    groupHom := eK.toMonoidHom
    lieHom := eL.toLieHom
    map_kAlgebra := fun X hX => (hK X).mp hX
    map_ad := hAd }
  let j : (Q).RelativePairHom R.harishChandraPair := {
    groupHom := eK.symm.toMonoidHom
    lieHom := eL.symm.toLieHom
    map_kAlgebra := fun X hX => (hK (eL.symm X)).mpr
      (by rw [eL.apply_symm_apply]; exact hX)
    map_ad := fun k X => by
      apply eL.injective
      change eL (eL.symm ((Q).ad k X)) = eL (R.harishChandraPair.ad (eK.symm k) (eL.symm X))
      rw [hAd, eK.apply_symm_apply, eL.apply_symm_apply, eL.apply_symm_apply] }
  let τ := (noncompactFinite n P.action).toRepresentation
  let σ := ξK.comp (harrisUnitaryK n Unit ()).subtype
  have hfσ (k : R.maximalCompact) (x : F) : f (κF k x) = σ (eK k) (f x) := hfK k x
  let αQ := τ.tprod σ
  let πQ := lieTensorRepresentation P.lie ξ
  let αS := αQ.comp p.groupHom
  let πS := πQ.comp p.lieHom
  have ePair (q : ℕ) : R.harishChandraPair.cohomology αS πS q ≃ₗ[ℂ]
      (Q).cohomology αQ πQ q := by
    refine cohomologyEquivOfSplitProjection p (fun _ => rfl) (fun _ => rfl) j ?_ ?_ ?_ ?_ q
    · intro k
      change αQ k = αQ (eK (eK.symm k))
      rw [eK.apply_symm_apply]
    · intro X
      change πQ X = πQ (eL (eL.symm X))
      rw [eL.apply_symm_apply]
    · exact eL.apply_symm_apply
    · intro X
      change X - eL.symm (eL X) ∈ R.kAlgebra
      rw [eL.symm_apply_apply, sub_self]
      exact LieSubalgebra.zero_mem _
  let A₁ := κV.tprod κF
  let L₁ := lieTensorRepresentation dV dF
  let eT := TensorProduct.congr v f
  let fT : coefficientIntertwiners A₁ L₁ αS πS := by
    refine ⟨eT.toLinearMap, mem_coefficientIntertwiners.mpr ⟨?_, ?_⟩⟩
    · intro k x
      induction x using TensorProduct.inductionOn with
      | tmul x y =>
        change eT (A₁ k (x ⊗ₜ[ℂ] y)) = αQ (eK k) (eT (x ⊗ₜ[ℂ] y))
        simp only [A₁, αQ, Representation.tprod_apply, TensorProduct.map_tmul,
          eT, TensorProduct.congr_tmul, hvK, hfσ, τ]
      | add x y hx hy => simp only [map_add, hx, hy]
    · intro X x
      induction x using TensorProduct.inductionOn with
      | tmul x y =>
        change eT (L₁ X (x ⊗ₜ[ℂ] y)) = πQ (eL X) (eT (x ⊗ₜ[ℂ] y))
        simp only [L₁, πQ, lieTensorRepresentation_tmul, map_add,
          eT, TensorProduct.congr_tmul, hvL, hfL]
      | add x y hx hy => simp only [map_add, hx, hy]
  have eValues (q : ℕ) : R.harishChandraPair.cohomology A₁ L₁ q ≃ₗ[ℂ]
      R.harishChandraPair.cohomology αS πS q :=
    R.harishChandraPair.cohomologyEquivOfValues fT eT.injective
      (fun _ _ _ x => ⟨eT.symm _, eT.apply_symm_apply _⟩) q
  let e (q : ℕ) : Q.cohomology αQ πQ q ≃ₗ[ℂ] R.cohomologyWithCoefficients κV dV κF dF q :=
    (ePair q).symm.trans (eValues q).symm
  refine ⟨fun q => ⟨e q⟩, ?_⟩
  have hdim : 2 * (n - 1) ≤ finrank ℂ R.complexLieAlgebra := by
    rw [← clozelTangentRank hn, eL.toLinearEquiv.finrank_eq]
    exact Submodule.finrank_quotient_le _
  unfold NoncompactRepresentation.eulerPoincare RealReductiveGroup.eulerPoincare
  calc
    _ = ∑ q ∈ Finset.range (finrank ℂ R.complexLieAlgebra + 1),
        (-1 : ℂ) ^ q * (finrank ℂ (Q.cohomology αQ πQ q) : ℂ) := by
      refine Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hdim)) ?_
      intro q _ hq
      have hd : 2 * (n - 1) < q := by
        simp only [Finset.mem_range, not_lt] at hq
        exact hq
      let : Subsingleton (Q.cohomology αQ πQ q) := clozelCohomologyZero hn αQ πQ hd
      simp only [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
    _ = _ := Finset.sum_congr rfl fun q _ => by rw [(e q).finrank_eq]

end Langlands.RealReductive.Bridge
