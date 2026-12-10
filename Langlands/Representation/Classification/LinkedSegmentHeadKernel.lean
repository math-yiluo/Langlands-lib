import Langlands.Representation.Aubert.LanglandsHeadDuality
import Langlands.Representation.Classification.LinkedSegmentSocleReverseProductStructureProof
import Langlands.Representation.Classification.LinkedSegmentSocleGluingProof
import Langlands.Representation.Classification.SegmentPrecedenceTruncation
import Langlands.Representation.Classification.SegmentHeadProductIrreducibilityProof
import Langlands.Representation.Smooth.IrreducibleClassDetection

/-!
# The kernel of the Langlands quotient for linked segment heads

The decreasing product of the special heads of two linked segments has a
Langlands quotient whose kernel is the product of the special heads of the union
and intersection. The proof uses the actual length-two segment-socle
filtration and the adjusted Aubert operator on exact classes.
-/

noncomputable section

namespace Langlands.Classification

open CategoryTheory GeneralLinear PadicField.TopologicalData
open SmoothRep SmoothRep.IrreducibleGrothendieckProof SmoothRep.FiniteLengthGrothendieckGroup
open Aubert Aubert.LanglandsHeadDuality Aubert.SegmentPolynomialSurjectivity

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)

private theorem socleInducedClass_eq_zeta
    (hx : BinaryProductExactnessStatement.{uF, uV} F T)
    (hl : GradedInductionRingLawsStatement F T hx)
    {n : ℕ} (d : T.SegmentProductDatum.{max uF uV, uF} n) (hd : d.HasSegmentSocles)
    (hf : letI := T.topology; d.induced.HasFiniteLength) :
    letI := T.topology
    gradedInclusion F T n (finiteLengthClass n F.Carrier d.induced hf) =
      zeta F T hx hl d.multisegment := by
  let := T.topology
  let := gradedInductionRing F T hx hl
  rw [Aubert.gradedInclusion_induced_eq_segmentPolynomialEvaluation
    F T hx hl d hd hf, zeta_multisegment_eq_prod]
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact MvPolynomial.eval₂Hom_X' _ _ _

set_option maxHeartbeats 1500000 in
private theorem linkedHeadPair_class {n : ℕ}
    (d e : T.SegmentProductDatum.{max uF uV, uF} n) (h₂ : d.length = 2)
    (hp : (d.segments ⟨1, by omega⟩).Precedes (d.segments ⟨0, by omega⟩))
    (U : T.Segment.{max uF uV, uF}) (I : Option (T.Segment.{max uF uV, uF}))
    (hUI : (d.segments ⟨0, by omega⟩).IsUnionIntersectionReplacement
      (d.segments ⟨1, by omega⟩) U I)
    (he : e.multisegment = (↑(U :: I.toList) : T.Multisegment.{max uF uV, uF}))
    (hE : e.HasSegmentHeads)
    (π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (hhead : d.IsLanglandsHead π)
    (hDfin : letI := T.topology; d.induced.HasFiniteLength)
    (hEfin : letI := T.topology; e.induced.HasFiniteLength)
    (hπfin : letI := T.topology; π.HasFiniteLength) :
    letI := T.topology
    finiteLengthClass n F.Carrier d.induced hDfin =
      finiteLengthClass n F.Carrier π hπfin + finiteLengthClass n F.Carrier e.induced hEfin := by
  let := T.topology
  obtain ⟨ψ⟩ := HarmonicAnalysis.padicUnitaryAdditiveCharacterExists F T
  let hx := binaryProductExactness.{uF, uV} F T
  let hl := gradedInductionRingLaws F T hx
  choose Z hZ using fun i : Fin d.length =>
    segmentZelevinskyConstituentExistence.{uF, max uF uV} F T (d.segments i)
  let dz : T.SegmentProductDatum.{max uF uV, uF} n := { d with blocks := Z }
  have hdz : dz.HasSegmentSocles := fun i => (hZ i).1
  obtain ⟨U', I', ez, hUI', hez, hEZ, hirrEZ, s, hs, ⟨htop⟩, _, _⟩ :=
    linkedSegmentSocleReverseProductStructure.{uF, max uF uV} F T n dz h₂ hdz hp
  obtain ⟨hU, hI⟩ := hUI.unique (cuspidalIntegralTwistFreeness F T) hUI'
  have hemulti : ez.multisegment = e.multisegment := by
    rw [SegmentProductDatum.multisegment, hez, ← hU, ← hI, he]
  let A := gradedSmooth s 0
  have hA : A.IsIrreducible := hs 0
  obtain ⟨j, hj⟩ := LinkedSegmentSocleGluingProof.exists_injective_gradedRepresentation_zero s
  have hlabel : IsLabel F T d.multisegment n (irreducibleIsoClass A hA) :=
    ⟨A, hA, rfl, dz, rfl, hhead.1, hdz, hA, j, hj⟩
  let hDzfin := Aubert.SegmentProductClass.hasFiniteLength_induced F T dz hdz
  let hEzfin := hasFiniteLength_of_isIrreducible hirrEZ
  have hseries : gradedInclusion.{uF, uV} F T n
      (finiteLengthClass n F.Carrier dz.induced hDzfin) =
      basisClass F T n (irreducibleIsoClass A hA) +
        gradedInclusion F T n (finiteLengthClass n F.Carrier ez.induced hEzfin) := by
    have h := congrArg (gradedInclusion.{uF, uV} F T n)
      (realize_seriesClass s hs hDzfin)
    rw [seriesClass, Fin.sum_univ_two, map_add, map_add] at h
    change basisClass F T n (irreducibleIsoClass A hA) +
        basisClass F T n (irreducibleIsoClass (gradedSmooth s 1) (hs 1)) = _ at h
    have htopClass : finiteLengthClass n F.Carrier (gradedSmooth s 1)
        (hasFiniteLength_of_isIrreducible (hs 1)) =
        finiteLengthClass n F.Carrier ez.induced hEzfin :=
      ofRepresentation_eq_of_equiv _ _ htop
    rw [basisClass_irreducibleIsoClass F T n (gradedSmooth s 1) (hs 1), htopClass] at h
    exact h.symm
  rw [socleInducedClass_eq_zeta F T hx hl dz hdz hDzfin,
    socleInducedClass_eq_zeta F T hx hl ez hEZ hEzfin, hemulti] at hseries
  have hπ : π.IsIrreducible := hhead.2.2.1
  have h := congrArg (gradedAdjustedOperator.{uF, uV} F T) hseries
  rw [map_add, gradedAdjustedOperator_label F T hx hl ψ d.multisegment n _ hlabel π hπ
    ⟨d, rfl, hhead⟩, basisClass_irreducibleIsoClass F T n π hπ] at h
  change gradedAdjustedOperator F T (zeta F T hx hl d.multisegment) = _ at h
  rw [← gradedAdjustedOperator_headInduced F T hx hl d hhead.2.1 hDfin,
    ← gradedAdjustedOperator_headInduced F T hx hl e hE hEfin,
    adjustedInvolutivity F T _, adjustedInvolutivity F T _, ← map_add] at h
  have h := congrArg (fun x : GradedGrothendieckGroup.{uF, uV} F T => x n) h
  simpa only [gradedInclusion_apply_self] using h

/-- The kernel of a Langlands quotient of the reverse product of two linked
special heads is the irreducible special-head product of the replacement. -/
def LinkedSegmentHeadKernel : Prop :=
  letI := T.topology
  ∀ (n : ℕ) (d e : T.SegmentProductDatum.{max uF uV, uF} n) (h₂ : d.length = 2),
    (d.segments ⟨1, by omega⟩).Precedes (d.segments ⟨0, by omega⟩) →
    ∀ (U : T.Segment.{max uF uV, uF}) (I : Option (T.Segment.{max uF uV, uF})),
      (d.segments ⟨0, by omega⟩).IsUnionIntersectionReplacement
          (d.segments ⟨1, by omega⟩) U I →
      e.multisegment = (↑(U :: I.toList) : T.Multisegment.{max uF uV, uF}) →
      e.HasSegmentHeads →
      ∀ π : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier),
        d.IsLanglandsHead π →
        ∀ q : d.induced.representation.IntertwiningMap π.representation,
          Function.Surjective q →
          Nonempty (q.ker.toRepresentation.Equiv e.induced.representation)

theorem linkedSegmentHeadKernel : LinkedSegmentHeadKernel.{uF, uV} F T := by
  let := T.topology
  intro n d e h₂ hp U I hUI he hE π hhead q hq
  have hn : n ≠ 0 := by
    have hle : d.length ≤ n := d.shape.length_le
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hEU : e.multisegment.IsUnlinked := by
    rw [he]
    intro A hA B hB
    cases I with
    | none =>
      simp at hA hB
      subst A
      subst B
      exact U.not_isLinked_self
    | some J =>
      have hsub : J.support ⊆ U.support := by
        have hI : J.support = _ := hUI.2
        rw [hI, hUI.1]
        exact fun _ h => Or.inl h.1
      simp at hA hB
      rcases hA with hA | hA <;> rcases hB with hB | hB <;> subst A <;> subst B
      · exact U.not_isLinked_self
      · exact fun h => h.2.1 hsub
      · exact fun h => h.1 hsub
      · exact J.not_isLinked_self
  have hEirr := (segmentHeadProductIrreducibility.{uF, max uF uV} F T m e hE).mpr hEU
  have hDfin := hasFiniteLength_induced_of_irreducible F T d
    (fun i => (hhead.2.1 i).isIrreducible)
  let hEfin := hasFiniteLength_of_isIrreducible hEirr
  let hπfin := hasFiniteLength_of_isIrreducible hhead.2.2.1
  have hc := linkedHeadPair_class F T d e h₂ hp U I hUI he hE π hhead hDfin hEfin hπfin
  let K := SmoothRep.subrepresentation d.induced q.ker
  have hK := subrepresentation_hasFiniteLength hDfin q.ker
  have hseq : IsShortExact (SmoothRep.hom (SmoothRep.subtype d.induced q.ker)) q := by
    refine ⟨subtype_injective _ _, hq, ?_⟩
    change LinearMap.range q.ker.toSubmodule.subtype = LinearMap.ker q.toLinearMap
    exact Submodule.range_subtype _
  have hses := ofRepresentation_shortExact hK hDfin hπfin hseq
  change finiteLengthClass _ F.Carrier d.induced hDfin =
    finiteLengthClass _ F.Carrier K hK + finiteLengthClass _ F.Carrier π hπfin at hses
  rw [hc, add_comm] at hses
  exact (ofRepresentation_eq_irreducible_iff K e.induced hK hEirr hEfin).mp
    (add_right_cancel hses).symm

end Langlands.Classification
