import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylOrbits
import Langlands.Representation.Plancherel.RationalUnitaryCharacterIso

/-! # Reindexing actual orbit representatives by a compact Weyl lift -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 650000

universe u uV

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylOrbits

section Pullback

variable {G H : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

private theorem pullback_symm_pullback (e : H ≃ₜ* G)
    (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := G)) :
    IrreducibleAdmissibleRep.pullback e.symm (IrreducibleAdmissibleRep.pullback e A) = A := by
  apply ObjectProperty.FullSubcategory.ext
  apply ObjectProperty.FullSubcategory.ext
  have h : (A.obj.representation.comp e.toMonoidHom).comp e.symm.toMonoidHom =
      A.obj.representation :=
    MonoidHom.ext fun g => congrArg A.obj.representation (e.apply_symm_apply g)
  exact congrArg Rep.of h

end Pullback

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : S.toGrp ⟶ G} {p q : SemistandardSpectralIndex i}
  (hP : torusCentralizer i ≤ p.levi) (K : OpenSubgroup (rationalPoints G))
  (n : CompactLift (p := p) (q := q) hP K)
  (m : LeviModel p) (m' : LeviModel q)

local instance orbitReindexSourceAffine : IsAffine m.scheme.X.left :=
  have := m.reductive.isAffineHom
  isAffine_of_isAffineHom m.scheme.X.hom
local instance orbitReindexTargetAffine : IsAffine m'.scheme.X.left :=
  have := m'.reductive.isAffineHom
  isAffine_of_isAffineHom m'.scheme.X.hom
local instance orbitReindexSourceTopology : TopologicalSpace (rationalPoints m.scheme) :=
  rationalPointTopology F m.scheme.X
local instance orbitReindexTargetTopology : TopologicalSpace (rationalPoints m'.scheme) :=
  rationalPointTopology F m'.scheme.X

/-- The inverse on unitary characters comes from restriction along the
inverse isomorphism of the representing Levi models. -/
def conjugateCharacterEquiv : unitaryUnramifiedCharacters m.normCharacters ≃ₜ*
    unitaryUnramifiedCharacters m'.normCharacters :=
  ((unitaryUnramifiedCharactersHomeomorph m.pointHomeomorph
    (fun a => (rationalNormCharacters m.scheme a).toMul)).symm.trans
      (rationalUnitaryCharacterIso (parameterIso hP K n m m'))).trans
        (unitaryUnramifiedCharactersHomeomorph m'.pointHomeomorph
          (fun a => (rationalNormCharacters m'.scheme a).toMul))

omit [LocallyOfFiniteType G.X.hom] in
theorem conjugateCharacterEquiv_apply (z : unitaryUnramifiedCharacters m.normCharacters) :
    conjugateCharacterEquiv hP K n m m' z = conjugateCharacter hP K n m m' z :=
  rfl

variable (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))

/-- Every literal target representative is the conjugate of a unique
literal source representative. -/
theorem conjugateRepresentative_bijective :
    Function.Bijective (conjugateRepresentative hP K n m m' π) := by
  let e := leviPullback hP K n
  let f := conjugateCharacterEquiv hP K n m m'
  constructor
  · intro A B h
    apply Subtype.ext
    have hv : IrreducibleAdmissibleRep.pullback e A.val =
        IrreducibleAdmissibleRep.pullback e B.val := congrArg Subtype.val h
    exact (pullback_symm_pullback e A.val).symm.trans
      ((congrArg (IrreducibleAdmissibleRep.pullback e.symm) hv).trans
        (pullback_symm_pullback e B.val))
  · intro B
    have hf (z : unitaryUnramifiedCharacters m'.normCharacters) (x : levi p) :
        (f.symm z).val x = z.val (e.symm x) := by
      have hw : (f (f.symm z)).val (e.symm x) = (f.symm z).val (e (e.symm x)) :=
        (congrArg (fun w => w.val (e.symm x))
          (conjugateCharacterEquiv_apply hP K n m m' (f.symm z))).trans
          (conjugateCharacter_apply hP K n m m' (f.symm z) (e.symm x))
      simpa only [ContinuousMulEquiv.apply_symm_apply] using hw.symm
    let A := pullbackRepresentative e.symm f.symm hf (conjugateBase hP K n π) B
    have hA : IrreducibleAdmissibleRep.pullback e.symm (conjugateBase hP K n π) = π :=
      pullback_symm_pullback e π
    obtain ⟨z, hz⟩ := A.property
    refine ⟨⟨A.val, z, ?_⟩, Subtype.ext ?_⟩
    · let a := unitaryUnramifiedInclusion m.normCharacters z
      exact (congrArg (fun X => SmoothDualClass.twist a.val.toMonoidHom
        (unramifiedCharacter_isOpen_ker m.normCharacters a) (Quotient.mk _ X)) hA).symm.trans hz
    · exact pullback_symm_pullback e.symm B.val

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylOrbits
