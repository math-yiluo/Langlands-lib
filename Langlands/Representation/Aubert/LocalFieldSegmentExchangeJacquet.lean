import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetStatement
import Langlands.AllFieldBZ.Representation.CuspidalSupport.CuspidalTensorProof
import Langlands.Representation.Aubert.JacquetCompatibilityStatement
import Langlands.Representation.Geometric.OuterReversalInduction
import Langlands.Representation.Tensor.ProductFiltration

/-! The full Jacquet modules of the segment endpoints are reversed tensors. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace Langlands.Aubert.LocalFieldGraded

open CategoryTheory GeneralLinear Geometric CuspidalSupport SmoothRep
open AllFieldBZ (LocalFieldPackage)
open AllFieldBZ.LocalFieldPackage.TopologicalData
open AllFieldBZ.Classification (SegmentFullJacquetStatement)
open OppositeCuspidalJacquetFiltration (leviReverseEquiv)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

/-- Coordinate reversal of the external tensor of equal-rank block factors. -/
private def reverseUniformTensorEquiv {K : Type uF} [Field K] {m r : ℕ} (hr : 0 < r)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Fin m → Representation ℂ (GeneralLinear r K) V) :
    letI : ∀ _ : Fin m, AddCommGroup V := fun _ => inferInstance
    letI : ∀ _ : Fin m, Module ℂ V := fun _ => inferInstance
    let B := BlockShape.uniform m r hr
    let h := conjugatesLevi_reversePermutation K B
    let ρ₀ := FiniteTensor.external (V := fun _ : Fin m => V) ρ
    let ρ₁ := FiniteTensor.external (V := fun _ : Fin m => V) (fun i : Fin m => ρ i.rev)
    (transport B.reverse B B.reversePermutation h ρ₀).Equiv ρ₁ := by
  letI : ∀ _ : Fin m, AddCommGroup V := fun _ => inferInstance
  letI : ∀ _ : Fin m, Module ℂ V := fun _ => inferInstance
  let B := BlockShape.uniform m r hr
  let h := conjugatesLevi_reversePermutation K B
  let τ := FiniteTensor.external ρ
  have he :
      transport B.reverse B B.reversePermutation h τ =
        τ.comp (leviReverseEquiv (R := K) B).toMonoidHom := by
    apply MonoidHom.ext
    intro g
    change τ ((leviConjugation B.reverse B B.reversePermutation h).symm g) = _
    rw [leviConjugation_outerReverse_symm]
    rfl
  let e := FiniteTensor.reindexEquiv Fin.revPerm ρ
  have hrev (g : B.Levi K) :
      leviReverseEquiv B g =
        (FiniteTensor.reindexGroup (fun _ : Fin m => GeneralLinear r K) Fin.revPerm).symm g := by
    funext i
    change g i.rev = _
    have hi := (FiniteTensor.reindexGroup_symm_apply_image
      (fun _ : Fin m => GeneralLinear r K) Fin.revPerm g i.rev).symm
    change g i.rev =
      (FiniteTensor.reindexGroup (fun _ : Fin m => GeneralLinear r K) Fin.revPerm).symm
        g i.rev.rev at hi
    simpa only [Fin.rev_rev] using hi
  let E : Representation.Equiv
      ((FiniteTensor.external ρ).comp (leviReverseEquiv B).toMonoidHom)
      (FiniteTensor.external (fun i => ρ i.rev)) :=
    Representation.Equiv.mk e.toLinearEquiv (fun g => by
      change e.toLinearEquiv.toLinearMap.comp (FiniteTensor.external ρ (leviReverseEquiv B g)) =
        (FiniteTensor.external (fun i => ρ i.rev) g).comp e.toLinearEquiv.toLinearMap
      rw [hrev]
      exact e.isIntertwining' g)
  exact (Langlands.equivOfRepresentationEq he).trans E

/-- The full socle Jacquet module is quasicuspidal, and the actual reversal
identifies it with the full Jacquet module of the special head. -/
theorem segmentEndpointJacquetReversal (hFull : SegmentFullJacquetStatement.{uF,uV} F T)
    (Δ : Segment.{uV,uF} T)
    (πZ πS : letI := T.topology;
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hZ : T.IsSegmentSocle Δ πZ) (hS : T.IsSegmentHead Δ πS) :
    letI := T.topology
    let B := BlockShape.uniform Δ.length Δ.rank Δ.rank_pos
    let J := (T.normalizedJacquetFunctor B.reverse).obj πZ
    let h := conjugatesLevi_reversePermutation F.Carrier B
    IsLeviQuasicuspidal B.reverse J.representation ∧
      Nonempty ((transport B.reverse B B.reversePermutation h J.representation).Equiv
        ((T.normalizedJacquetFunctor B).obj πS).representation) := by
  let := T.topology
  intro B J h
  obtain ⟨A, hA, hi, j, hj, -⟩ := hZ
  obtain ⟨A', hA', hHead⟩ := hS
  let e := SmoothRep.equivOfIso (T.segmentInducedIsoOfRepresented Δ hA' hA)
  obtain ⟨hi', q, hq, -⟩ := hHead.of_equiv e
  let ρ : Fin Δ.length → Representation ℂ (GeneralLinear Δ.rank F.Carrier) A.obj :=
    fun i => (T.segmentFactor Δ A i).obj.representation
  obtain ⟨eZ⟩ := (hFull Δ A πZ hA).1 ⟨hi, j, hj⟩
  obtain ⟨eS⟩ := (hFull Δ A πS hA).2 ⟨hi', q, hq⟩
  have hqc := (AllFieldBZ.CuspidalSupport.glCuspidalTensor F T Δ.degree Δ.degree_pos
    B (T.segmentFactor Δ A)).2.2
  refine ⟨(isLeviQuasicuspidal_iff_of_equiv B eZ).mpr hqc, ?_⟩
  let eZ' := FiniteTensorFiltration.compCongr eZ
    (leviConjugation B.reverse B B.reversePermutation h).symm.toMonoidHom
  exact ⟨eZ'.trans ((reverseUniformTensorEquiv (K := F.Carrier) Δ.rank_pos ρ).trans eS.symm)⟩

end Langlands.Aubert.LocalFieldGraded
