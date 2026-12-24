import Langlands.Representation.Plancherel.StandardCuspidalNativeJacquetInputs
import Langlands.Representation.Plancherel.RationalTwistStabilizer
import Langlands.Representation.Aubert.General.StandardFamilyStructure
import Langlands.GroupScheme.Dynamic.FiberwiseContainment
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Rational.SmoothMaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.GroupScheme.Rational.RelativeRootSystemProof

/-! # Intrinsic and standard Jacquet vanishing on rational points -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Aubert.General.RationalPointFamily

namespace Langlands.CuspidalSupport

universe u v

/-- A rational parabolic is proper as a subgroup functor exactly when its
inclusion is not an isomorphism. -/
theorem range_ne_top_iff_not_isIso {F : Type u} [Field F]
    {P G : GroupScheme (Spec (CommRingCat.of F))} (p : P ⟶ G) (hp : IsParabolicSubgroup p) :
    SubgroupFunctor.range p ≠ ⊤ ↔ ¬ IsIso p := by
  apply not_congr
  constructor
  · intro heq
    let : IsClosedImmersion p.hom.hom.left := hp.isClosedSubgroup
    let : Mono p.hom.hom := Over.mono_of_mono_left _
    have : IsIso ((Mon.forget _).map p.hom) := DynamicContainment.isIso_of_range_eq_top p heq
    have : IsIso ((Grp.forget₂Mon _).map p) := isIso_of_reflects_iso p.hom (Mon.forget _)
    exact isIso_of_reflects_iso p (Grp.forget₂Mon _)
  · intro hiso
    have : IsIso p.hom.hom := (Grp.forget (Over _)).map_isIso p
    apply SubgroupFunctor.ext
    intro S
    apply top_unique
    intro x _
    exact SubgroupFunctor.mem_range.mpr ⟨x ≫ inv p.hom.hom, by simp⟩

/-- Proper standard Jacquet vanishing on the canonical rational point group.
The decomposition, closedness and finiteness data for `IsCuspidal` are canonical. -/
abbrev StandardRationalJacquetVanishing
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice T)
    (hν : haveI := hG.isAffineHom
          IsGenericCocharacter i ν)
    (A : haveI := hG.isAffineHom
         haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
         letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
         SmoothRep.{0, u, v} ℂ (rationalPoints G)) : Prop :=
  haveI := hG.isAffineHom
  haveI := hG.smooth
  haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  haveI := hi.isSplitSubtorus.mono
  letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  haveI := BruhatTits.localField_t2Space F
  haveI : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  haveI := Plancherel.rationalPoints_nonarchimedeanGroup G
  letI := simpleRelativeRootFintype i (relativeRootSystem F G hG T i hi) hi.isSplitSubtorus.1 ν
  IsCuspidal (parabolic i ν) (levi i ν) (unipotent i ν)
    (isSemidirectDecomposition_of_standardCocharacterStatement i ν standardCocharacter hG hi hν)
    (isClosed_unipotent_of_isNonarchimedeanLocalField i ν) A

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Testing all rational radicals is equivalent to testing all represented
proper parabolics equipped with a Levi decomposition. -/
theorem properRationalJacquetVanishing_iff_isSupercuspidal (hG : IsConnectedReductive G) :
    haveI := hG.isAffineHom
    haveI := hG.smooth
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    haveI := BruhatTits.localField_t2Space F
    haveI : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
    haveI := Plancherel.rationalPoints_nonarchimedeanGroup G
    ∀ A : SmoothRep.{0, u, v} ℂ (rationalPoints G),
      Plancherel.ProperRationalJacquetVanishing A.representation ↔
        RepresentedParabolic.IsSupercuspidal A := by
  have := hG.isAffineHom
  have := hG.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  have := BruhatTits.localField_t2Space F
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have := Plancherel.rationalPoints_nonarchimedeanGroup G
  intro A
  constructor
  · intro hA P M U p l r hp hl hr hmul hproper
    exact hA P U p r hp ((range_ne_top_iff_not_isIso p hp).mpr hproper) hr
  · intro hA
    obtain ⟨T, i, ν, hi, hν⟩ := exists_maximalSplitTorus_genericCocharacter hG
    have := hi.isSplitSubtorus.mono
    have hRoots := relativeRootSystem F G hG T i hi
    let := simpleRelativeRootFintype i hRoots hi.isSplitSubtorus.1 ν
    have hU := isClosed_unipotent_of_isNonarchimedeanLocalField i ν
    have hc := RepresentedParabolic.isCuspidal_of_all_represented_parabolics_of_standardCocharacter
      i ν standardCocharacter hG hi hν hRoots hU A hA
    exact Plancherel.properRationalJacquetVanishing_of_isCuspidal i ν parabolicDynamic
      smoothMaximalSplitTorusConjugacy hG hi hν hRoots _ hU A hc

/-- Vanishing along all proper rational parabolics can be tested on the
proper standard parabolics of any maximal split torus and generic cocharacter. -/
theorem properRationalJacquetVanishing_iff_isCuspidal (hG : IsConnectedReductive G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice T) :
    haveI := hG.isAffineHom
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    ∀ (hν : IsGenericCocharacter i ν) (A : SmoothRep.{0, u, v} ℂ (rationalPoints G)),
      Plancherel.ProperRationalJacquetVanishing A.representation ↔
        StandardRationalJacquetVanishing hG i hi ν hν A := by
  have := hG.isAffineHom
  have := hG.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  have := BruhatTits.localField_t2Space F
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have := Plancherel.rationalPoints_nonarchimedeanGroup G
  have := hi.isSplitSubtorus.mono
  have hRoots := relativeRootSystem F G hG T i hi
  let := simpleRelativeRootFintype i hRoots hi.isSplitSubtorus.1 ν
  intro hν A
  exact (properRationalJacquetVanishing_iff_isSupercuspidal hG A).trans
    (RepresentedParabolic.isSupercuspidal_iff_isCuspidal i ν parabolicDynamic
      standardCocharacter smoothMaximalSplitTorusConjugacy hG hi hν hRoots
      (isClosed_unipotent_of_isNonarchimedeanLocalField i ν) A)

end Langlands.CuspidalSupport
