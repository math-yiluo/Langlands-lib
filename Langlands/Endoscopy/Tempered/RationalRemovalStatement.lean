import Langlands.Endoscopy.Tempered.PinnedHeredityStatement
import Langlands.Endoscopy.Tempered.InductionSplittingStatement
import Langlands.Endoscopy.Tempered.ConnectedRemovalStatement
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation

/-! # Scalar comparison for normalized induction on rational points -/
noncomputable section
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Whittaker Induction Generic
open GenericIntertwining GenericIntertwining.RationalWeyl
open Plancherel.DynamicOppositeStandardIntertwining RationalHeredity

universe g x j y h a w o p k l t u v s

section
variable {G : Type g} [Group G] [TopologicalSpace G] {J : Type j} {X : J → Type x}
  [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)]

/-- One fixed inducing class has a generic irreducible subrepresentation
on which the paired operator is the identity. -/
def FixesOneCopy (R : ∀ b, Representation ℂ G (X b))
    (T : ∀ b, (R b).IntertwiningMap (R b)) (U : Subgroup G) (χ : U →* ℂˣ) : Prop :=
  ∃ (b : J) (Y : Type y) (_ : AddCommGroup Y) (_ : Module ℂ Y)
    (π : Representation ℂ G Y) (emb : π.IntertwiningMap (R b)),
      π.IsIrreducible ∧ Nontrivial (functionals U χ π) ∧ emb ≠ 0 ∧ ∀ z, T b (emb z) = emb z

/-- Admissibility, a normalized nonzero test, finite splittings and comparison
for every splitting with a regular orbital calculation on matching tests. -/
def RemovalResult [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G] (dg : Measure G)
    [dg.IsHaarMeasure] [Fintype J] (R : ∀ b, Representation ℂ G (X b))
    (T : ∀ b, (R b).IntertwiningMap (R b)) (U : Subgroup G) (χ : U →* ℂˣ) : Prop :=
  ∃ hR : ∀ b, IsAdmissible (R b),
    (∃ f : SchwartzBruhat G, f ≠ 0 ∧ operatorSum dg R hR T f = 1) ∧
    (∀ b, Nonempty (Splitting.{g,x,x,0} (R b))) ∧
    ∀ D : ∀ b, Splitting.{g,x,x,0} (R b), FixesGeneric T D U χ ∧
      ∀ {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
        [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
        [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
        {A : Type a} [Fintype A] (σ : CharacterFamily.{h,a,w} H A)
        (matchTest : SchwartzBruhat G → SchwartzBruhat H → Prop)
        {B : Type p} [Fintype B] (U' : B → Subgroup H) (χ' : ∀ r, U' r →* ℂˣ),
        RegularTest.{g,h,j,a,x,w,o,p,k,l} dg ν (occurrenceFamily D) σ
          matchTest U χ U' χ' →
        ∀ {S : Type t} [One S] (d : B → A → S → ℂ) (weight : A → ℂ),
          (∀ r b, d r b 1 = weight b) →
          (∀ r, SmoothStrong (U' r) (χ' r) σ.rep (d r)) →
          ∀ e : ℂ, Proportional matchTest (operatorSum dg R hR T) (σ.weighted ν weight) e →
          e = 1 ∧ ∀ f f', matchTest f f' → σ.weighted ν weight f' = operatorSum dg R hR T f

end

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
/-- Use the inherited simple-root character for a dominant inducing cocharacter.
The operator hypothesis is on a single generic image, independently of a splitting. -/
def RationalRemovalStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i) (ν ζ : cocharacterLattice T),
    haveI := hG.isAffineHom
    haveI := hG.smooth
    haveI := hi.isSplitSubtorus.mono
    haveI := (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).fintype
    letI : TotallyDisconnectedSpace (RationalPoint F G.X) :=
      rationalPoint_totallyDisconnectedSpace_of_localField F G.X
    let D := datum (CommGroupScheme.groupHom ζ ≫ i)
    let U := radical (CommGroupScheme.groupHom ν ≫ i)
    IsGenericCocharacter i ν → Dominant i ν ζ →
    ∀ (C : SimpleCoordinates i ν) (ψ : UnitaryAdditiveCharacter F),
    (∀ a, Continuous (C.entry a)) →
    (∃ w : normalizerPoints i, Aligned i ν ζ w ∧ C.Compatible ζ w) →
    let χ := C.phase ψ
    let Uₘ := standardPart i ν ζ
    let χₘ := χ.comp (standardInclusion i ν ζ)
    ∀ [MeasurableSpace (RationalPoint F G.X)] [BorelSpace (RationalPoint F G.X)]
      (dg : Measure (RationalPoint F G.X)) [dg.IsHaarMeasure]
      {J : Type j} [Fintype J] (ρ : CharacterFamily.{u,j,v} D.M J)
      {Sₘ : Type s} (dₘ : J → Sₘ → ℂ) (W : Lift D D),
      (∀ b, IsUnitarizable (ρ.rep b)) →
      (∀ b, Nontrivial (functionals Uₘ χₘ (ρ.rep b)) →
        Module.finrank ℂ (functionals Uₘ χₘ (ρ.rep b)) = 1) →
      SmoothStrong Uₘ χₘ ρ.rep dₘ →
      let R := fixedInduction D.P D.split.projection D.half ρ W.levi.toMulEquiv
      ∀ A : ∀ b, (R b).IntertwiningMap (R b),
        FixesOneCopy.{u,max u v,j,y} R A U χ →
        RemovalResult.{u,max u v,j,h,a,w,o,p,k,l,t} dg R A U χ

end Langlands.Endoscopy.Tempered
