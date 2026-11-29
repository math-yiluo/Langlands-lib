import Langlands.Representation.Aubert.LocalFieldSegmentJacquetDetectionStatement
import Langlands.Representation.Aubert.SegmentJacquetDetection
import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetTensorScalars
import Langlands.AllFieldBZ.Representation.CuspidalSupport.AssociatedProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.InducedJacquetCount
import Langlands.AllFieldBZ.Representation.CuspidalSupport.MinimalJacquetProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.NonassociatedJacquetSubquotientsProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.JacquetSubquotientProof
import Langlands.Representation.Classification.SegmentSocleJacquetReduction

/-! Full normalized Jacquet detection in the exact segment class lattice. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

namespace Langlands.Aubert.LocalFieldGraded

open GeneralLinear SmoothRep VirtualRepresentation
open SmoothRep.IrreducibleGrothendieckProof SmoothRep.IrreducibleOperator
open AllFieldBZ (LocalFieldPackage)
open AllFieldBZ.LocalFieldPackage.TopologicalData
open Langlands.CuspidalSupport (IsLeviQuasicuspidal LevisAssociated)
open AllFieldBZ.Classification.SegmentFullJacquet
open Langlands.Classification.SegmentSocleJacquetReduction
  (size_eq_of_levisAssociated_uniform eq_uniform_of_size_eq)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

section Factors

variable {n : ℕ} (B : BlockShape n)
  (hL : letI := T.topology;
    PreservesFiniteLength (T.normalizedJacquetFunctor.{uF,max uF uV} B))
  (hE : letI := T.topology;
    PreservesFiniteLengthShortExact (T.normalizedJacquetFunctor.{uF,max uF uV} B))

theorem jacquetOnFactors_factorMap :
    letI := T.topology
    ∀ x : SmoothRep.FiniteLengthGrothendieckGroup.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier),
      jacquetOnFactors T B hL hE (factorMap x) =
        factorMap (SmoothRep.FiniteLengthGrothendieckGroup.map
          (T.normalizedJacquetFunctor B) hL hE x) := by
  let := T.topology
  intro x
  change factorMap (SmoothRep.FiniteLengthGrothendieckGroup.map
    (T.normalizedJacquetFunctor B) hL hE
    (realizeIrreducibles ℂ (GeneralLinear n F.Carrier) (factorMap x))) = _
  rw [show realizeIrreducibles ℂ (GeneralLinear n F.Carrier) (factorMap x) = x
    from LinearMap.congr_fun realize_comp_factorMap x]

theorem jacquetOnFactors_compositionFactors :
    letI := T.topology
    ∀ (P : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier))
      (hP : P.HasFiniteLength),
      jacquetOnFactors T B hL hE (compositionFactors ⟨P,hP⟩) =
        compositionFactors ⟨(T.normalizedJacquetFunctor B).obj P, hL P hP⟩ := by
  let := T.topology
  intro P hP
  rw [← factorMap_ofRepresentation P hP, jacquetOnFactors_factorMap,
    SmoothRep.FiniteLengthGrothendieckGroup.map_ofRepresentation, factorMap_ofRepresentation]

theorem jacquetOnFactors_generator :
    letI := T.topology
    ∀ (P : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier))
      (hP : P.IsIrreducible),
      jacquetOnFactors T B hL hE (generator (irreducibleIsoClass P hP)) =
        compositionFactors
          ⟨(T.normalizedJacquetFunctor B).obj P, hL P (hasFiniteLength_of_isIrreducible hP)⟩ := by
  let := T.topology
  intro P hP
  rw [← compositionFactors_irreducible P hP]
  exact jacquetOnFactors_compositionFactors T B hL hE P (hasFiniteLength_of_isIrreducible hP)

end Factors

private theorem uniformInductionJacquet_nontrivial {m r : ℕ} (hr : 0 < r) :
    letI := T.topology
    ∀ (σ : SmoothRep.{0,uF,uV} ℂ ((BlockShape.uniform m r hr).Levi F.Carrier)),
      IsLeviQuasicuspidal (BlockShape.uniform m r hr) σ.representation →
      ∀ (Q : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (m * r) F.Carrier)),
        IsSubquotient Q ((T.normalizedParabolicInductionFunctor
          (BlockShape.uniform m r hr)).obj σ) →
        Nontrivial Q → Nontrivial ((T.normalizedJacquetFunctor
          (BlockShape.uniform m r hr)).obj Q) := by
  let := T.topology
  intro σ hσ Q hsub hQ
  let B := BlockShape.uniform m r hr
  obtain ⟨C, hC, hqc⟩ := AllFieldBZ.CuspidalSupport.minimalNonzeroJacquet.{uF,max uF uV}
    F T (m * r) Q hQ
  by_cases hassoc : LevisAssociated (F := F.Carrier) B C
  · have hshape := eq_uniform_of_size_eq hr C (size_eq_of_levisAssociated_uniform hr hassoc)
    subst C
    exact hC
  · have hsubJ := AllFieldBZ.CuspidalSupport.normalizedJacquetSubquotient.{uF,max uF uV}
      F T (m * r) C _ _ hsub
    have hzero := AllFieldBZ.CuspidalSupport.nonassociatedJacquetSubquotients.{uF,uV}
      F T (m * r) B C σ hσ hassoc _ hsubJ hqc
    exact False.elim (@not_subsingleton _ hC hzero)

private theorem fullJacquet_multiplicity_le_one
    (Δ : Segment.{uV,uF} T)
    (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := Δ.rank)) :
    letI := T.topology
    let B := BlockShape.uniform Δ.length Δ.rank Δ.rank_pos
    let σ := FiniteTensor.externalSmoothObject (fun i : Fin B.length => (T.segmentFactor Δ A i).obj)
    let X := (T.normalizedJacquetFunctor B).obj ((T.normalizedParabolicInductionFunctor.{uF,uV} B).obj σ)
    ∀ (h : X.HasFiniteLength) d, compositionFactors ⟨X, h⟩ d ≤ 1 := by
  let := T.topology
  intro B σ X h
  let p : Equiv.Perm (Fin Δ.length) := 1
  have hσ := tensor_irreducible_cuspidal T Δ.length_pos Δ.rank_pos A p
  obtain ⟨ω, hω⟩ := exists_hasScalarCharacter T A
  obtain ⟨-, N, e, s, hsEq⟩ := (AllFieldBZ.CuspidalSupport.associatedJacquetFiltration.{uF,uV}
    F T Δ.degree) B B σ hσ.2.2 (LevisAssociated.refl B)
  let c : Fin N → ℂ := fun i =>
    segmentScalar T ω Δ.rank Δ.length (blockPerm F (e i) * p.symm : Equiv.Perm (Fin Δ.length))
  have hc : Function.Injective c := fun _ _ h =>
    e.injective (blockPerm_injective F (mul_right_cancel
      (segmentScalar_injective T ω Δ.rank_pos Δ.length h)))
  have hs : s.HasSimpleFactors := fun i =>
    (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv (hsEq i).some).mpr
      (AllFieldBZ.CuspidalSupport.JacquetLength.isIrreducible_transport _ _ hσ.1)
  have hgr i v : (s.gradedRepresentation i).ρ (separatingScalar F T Δ.length Δ.rank Δ.rank_pos) v =
      c i • v :=
    CentralEigenspaceSplitting.apply_eq_smul_of_equiv (hsEq i).some _ _
      (transported_tensor_scalar T Δ.rank_pos A ω hω p (e i)) v
  exact compositionFactors_le_one_of_scalarSeparatedSeries ⟨X, h⟩ s hs
    (separatingScalar F T Δ.length Δ.rank Δ.rank_pos) c hc hgr

/-- Full normalized Jacquet restriction detects effectivity on the actual
irreducible constituent support of the increasing segment induction. -/
theorem localFieldSegmentJacquetDetection :
    LocalFieldSegmentJacquetDetectionStatement.{uF,uV} T := by
  let := T.topology
  intro Δ A _hA B σ P hP hL hE w hw hJw
  let J := jacquetOnFactors T B hL hE
  let v := compositionFactors ⟨P,hP⟩
  have hpositive : ∀ i ∈ v.support, J (generator i) ∈ effective := by
    intro i _
    obtain ⟨Q, hQ, rfl⟩ := IrreducibleIsoClass.exists_eq i
    change jacquetOnFactors T B hL hE (generator (irreducibleIsoClass Q hQ)) ∈ effective
    rw [jacquetOnFactors_generator]
    exact compositionFactors_effective _
  have hnonzero : ∀ i ∈ v.support, J (generator i) ≠ 0 := by
    intro i hi
    obtain ⟨Q, hQ, rfl⟩ := IrreducibleIsoClass.exists_eq i
    have hsub := (mem_support_compositionFactors_iff_isSubquotient ⟨P,hP⟩ Q hQ).mp hi
    have hσ := tensor_irreducible_cuspidal T Δ.length_pos Δ.rank_pos A 1
    have hQ' : Nontrivial Q := by
      obtain ⟨x,hx⟩ := CentralEigenspaceSplitting.exists_ne_zero_of_isIrreducible hQ
      exact ⟨⟨x,0,hx⟩⟩
    have hJ := uniformInductionJacquet_nontrivial T Δ.rank_pos σ hσ.2.2 Q hsub hQ'
    change jacquetOnFactors T B hL hE (generator (irreducibleIsoClass Q hQ)) ≠ 0
    rw [jacquetOnFactors_generator]
    exact compositionFactors_ne_zero_of_nontrivial _ hJ
  have hfree : ∀ i, J v i ≤ 1 := by
    intro i
    change jacquetOnFactors T B hL hE (compositionFactors ⟨P,hP⟩) i ≤ 1
    rw [jacquetOnFactors_compositionFactors]
    exact fullJacquet_multiplicity_le_one.{uF,uV} T Δ A (hL P hP) i
  exact effective_of_effective_image_on_support J v (compositionFactors_effective _)
    hpositive hnonzero hfree w hw hJw

end Langlands.Aubert.LocalFieldGraded
