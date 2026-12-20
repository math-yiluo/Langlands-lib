import Langlands.Endoscopy.Classification.LocalConnectedAubert
import Langlands.Representation.Aubert.General.CanonicalRationalStructure
import Langlands.Representation.Aubert.General.RationalSharpIrreducibleProof
import Langlands.Representation.Aubert.General.RationalSharpClassFormulaProof
import Langlands.Representation.Aubert.General.RationalCuspidalSeriesExistenceProof
import Langlands.Representation.Aubert.General.RationalFiniteLengthAdmissibleProof
import Langlands.Representation.Aubert.General.RationalInvolutivityProof
import Langlands.GroupScheme.Rational.StandardLeviCentralDirectionsProof
import Langlands.GroupScheme.Rational.StandardLeviSplitComponentProof
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation

/-! # The connected packet operator on rational points -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Classification.LocalGroup
open GroupScheme Aubert.General Aubert.General.RationalPointFamily
open Langlands.AlgebraicGeometry.PointTopology
universe u v
variable (k : Type u) [Field k]

/-- The geometric choices for a system of rational standard parabolics. -/
structure RationalChart where
  G : GroupScheme (Spec (CommRingCat.of k))
  reductive : IsConnectedReductive G
  T : CommGroupScheme (Spec (CommRingCat.of k))
  i : T.toGrp ⟶ G
  maximal : IsMaximalSplitTorus i
  ν : cocharacterLattice T
  generic : haveI := reductive.isAffineHom; IsGenericCocharacter i ν

namespace RationalChart
variable {k} (D : RationalChart k)

instance affineHom : IsAffineHom D.G.X.hom := D.reductive.isAffineHom
instance mono : Mono D.i.hom.hom.left := D.maximal.isSplitSubtorus.mono

abbrev Roots := SimpleRoot D.i D.ν

instance rootFintype : Fintype D.Roots :=
  simpleRelativeRootFintype D.i (relativeRootSystem k D.G D.reductive D.T D.i D.maximal)
    D.maximal.isSplitSubtorus.1 D.ν

instance rootOrder : LinearOrder D.Roots :=
  LinearOrder.lift' (Fintype.equivFin D.Roots) (Fintype.equivFin D.Roots).injective

/-- Ambient split-center dimension in the simple-root coordinates. -/
def centerRank := splitTorusRank D.T - Fintype.card D.Roots

theorem exponent_eq (I : Finset D.Roots) :
    ConnectedSystem.exponent D.centerRank I =
      rationalCharacterRank (Standard.leviScheme D.i D.ν (rootSet D.i D.ν I)) := by
  have hr : Fintype.card D.Roots ≤ splitTorusRank D.T := by
    have h := (standardLeviCentralDirections.1 k D.G D.reductive D.T D.i D.maximal D.ν
      D.generic (simpleRelativeRoots D.i D.ν) (Set.Subset.refl _)).2.2.2.2
    change _ + Nat.card D.Roots = _ at h
    rw [Nat.card_eq_fintype_card] at h
    omega
  have hc : Nat.card (rootSet D.i D.ν I) = I.card := by
    rw [Nat.card_coe_set_eq, rootSet, Set.ncard_image_of_injective _ Subtype.val_injective]
    simp
  obtain ⟨_, A, a, _, ha, _⟩ := standardLeviSplitComponentStatement k D.G D.reductive D.T D.i
    D.maximal D.ν D.generic (rootSet D.i D.ν I) (rootSet_subset D.i D.ν I)
  obtain ⟨_, _, _, _, _, _, _, hT, hA⟩ := (standardLeviCentralDirections.2 k D.G
    D.reductive D.T D.i D.maximal D.ν D.generic _ (rootSet_subset D.i D.ν I) _ _
    (Standard.isClosedSubgroup_leviHom D.i D.ν _) (Standard.isRepresentedBy_leviHom D.i D.ν _)).2
      A a ha
  have := Finset.card_le_univ I
  unfold ConnectedSystem.exponent centerRank
  rw [hA]
  omega

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

abbrev X := RationalPoint k D.G.X
instance affine : IsAffine D.G.X.left := isAffine_of_isAffineHom D.G.X.hom
instance top : TopologicalSpace D.X := pointTopology
instance nonarchimedean : NonarchimedeanGroup D.X := by
  let := D.reductive.smooth
  exact Plancherel.rationalPoints_nonarchimedeanGroup D.G
instance t2 : T2Space D.X := by
  let : T2Space k := BruhatTits.localField_t2Space k
  exact rationalPoint_t2Space k D.G
instance lc : LocallyCompactSpace D.X := by
  let := D.reductive.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  exact rationalPoint_locallyCompactSpace k D.G
instance td : TotallyDisconnectedSpace D.X :=
  rationalPoint_totallyDisconnectedSpace_of_localField k D.G.X
instance secondCountable : SecondCountableTopology D.X :=
  reductiveRationalPoint_secondCountable k D.G D.reductive
instance meas : MeasurableSpace D.X := borel D.X
instance borelSpace : BorelSpace D.X := ⟨rfl⟩

variable (mG : Measure D.X) [mG.IsHaarMeasure]

/-- The rational points with their canonical topology and the supplied Haar measure. -/
abbrev group : LocalGroup.{u} where
  X := D.X
  haar := mG
  identity := ⊤

/-- All connected inputs from the actual rational standard parabolics. -/
def system : ConnectedSystem.{u,u,max (u+1) v} (D.group mG) D.Roots := by
  let hU := canonicalStandardUnipotent_isClosed D.reductive D.i D.ν D.maximal D.generic
  let hM := canonicalStandardLevi_isClosed D.i D.ν
  let hUc := standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
    D.i D.ν standardCocharacter D.reductive D.maximal D.generic
  have roots := relativeRootSystem k D.G D.reductive D.T D.i D.maximal
  obtain ⟨hN,hZ⟩ := rationalWeylComparison k D.G D.reductive D.T D.i D.maximal
  exact {
    connected := fun _ => Subgroup.mem_top _
    P := parabolic D.i D.ν
    M := levi D.i D.ν
    U := unipotent D.i D.ν
    h := isSemidirectDecomposition_of_standardCocharacterStatement D.i D.ν
      standardCocharacter D.reductive D.maximal D.generic
    closed := hU
    unimodular := standardUnipotent_isUnimodular D.i D.ν hU hUc
    hP := standardParabolic_monotone D.i D.ν standardParabolicOrder D.reductive D.maximal D.generic
    hU := standardUnipotent_antitone D.i D.ν standardParabolicOrder D.reductive D.maximal D.generic
    hM := hM
    hL := isSemidirectDecomposition_in_levi D.i D.ν standardLeviIntersection D.reductive
      D.maximal D.generic
    assoc := rootAssociation D.i D.ν hN hZ
    refl := rootAssociation_one D.i D.ν hN hZ
    finite := canonicalStandardParabolicFiniteLength.{u,v} D.reductive D.i D.ν D.maximal D.generic
      dynamicInductionFiniteLength dynamicJacquetFiniteLength
    adm := rationalPointsFiniteLengthAdmissible.{u,max (u+1) v} k D.G D.reductive
    series := rationalCuspidalSeriesExistence.{u,v} k D.G D.reductive D.T D.i D.maximal D.ν
      D.generic standardCocharacter standardLeviIntersection roots hU hM
    simple := rationalSharpIrreducible.{u,v} k D.G D.reductive D.T D.i D.maximal D.ν D.generic
      standardCocharacter standardParabolicOrder standardLeviIntersection roots hU hM hUc
    formula := rationalSharpClassFormula.{u,v} k D.G D.reductive D.T D.i D.maximal D.ν D.generic
      standardCocharacter standardParabolicOrder standardLeviIntersection roots hN hZ hU hM hUc
    involutive := rationalInvolutivity.{u,v} k D.G D.reductive D.T D.i D.maximal D.ν D.generic
      standardCocharacter roots hU
      (isClosed_standard_parabolic D.i D.ν standardCocharacter D.reductive D.maximal D.generic)
      (continuous_standard_projection D.i D.ν standardCocharacter D.reductive D.maximal D.generic)
      hUc
      (standardInduction_preservesFiniteLength_of_dynamic D.i D.ν standardCocharacter D.reductive
        D.maximal D.generic hU dynamicInductionFiniteLength)
      (standardJacquet_preservesFiniteLength_of_dynamic D.i D.ν standardCocharacter D.reductive
        D.maximal D.generic hU dynamicJacquetFiniteLength) }

/-- The model on the admissible labels of the local rational group. -/
def models : AubertModels.{u,max (u+1) v} (D.group mG) :=
  (D.system.{u,v} mG).models D.centerRank

variable (π : (D.group mG).Irr.{u,max (u+1) v})

theorem rank_eq :
    (D.models.{u,v} mG).rank π = rationalCharacterRank
      (Standard.leviScheme D.i D.ν (rootSet D.i D.ν ((D.system.{u,v} mG).support π))) :=
  D.exponent_eq _

/-- The ordinary virtual distribution in the geometric sign convention. -/
theorem inner_eq :
    (D.models.{u,v} mG).inner π = ∑ I : Finset D.Roots,
      (-1 : ℤ) ^ rationalCharacterRank (Standard.leviScheme D.i D.ν (rootSet D.i D.ν I)) •
        Character.distribution mG ((D.system.{u,v} mG).term π I).representation
          ((D.system.{u,v} mG).adm _ ((D.system.{u,v} mG).term_length π I)) := by
  simp only [models, ConnectedSystem.models, ConnectedSystem.inner, exponent_eq]

theorem computes : (D.models mG).Computes π :=
  (D.system.{u,v} mG).computes D.centerRank π

open SmoothRep SmoothRep.FiniteLengthGrothendieckGroup

/-- The unadjusted operator on the selected packet representatives. -/
theorem canonical_class :
    canonicalRationalAlternatingOperator.{u,v} D.reductive D.i D.ν D.maximal D.generic
        dynamicInductionFiniteLength dynamicJacquetFiniteLength
        (ofRepresentation ((D.group mG).model π) (ConnectedSystem.length π)) =
      (-1 : ℤ) ^ ((D.system.{u,v} mG).support π).card •
        ofRepresentation ((D.group mG).model ((D.models mG).dual π))
          (ConnectedSystem.length ((D.models mG).dual π)) := by
  let c := ((D.models mG).dual π).val
  obtain ⟨e⟩ := (irreducibleIsoClass_eq_iff_nonempty_equiv
    c.exists_eq.choose_spec.choose ((D.models mG).irreducible π)).mp
      c.exists_eq.choose_spec.choose_spec
  refine ((D.system.{u,v} mG).op_class π).trans ?_
  exact congrArg (fun x => (-1 : ℤ) ^ ((D.system.{u,v} mG).support π).card • x)
    (ofRepresentation_eq_of_equiv _ _ e.symm)

end RationalChart
end Langlands.Endoscopy.Classification.LocalGroup
