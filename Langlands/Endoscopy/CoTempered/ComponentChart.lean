import Langlands.Endoscopy.CoTempered.ComponentOccurrence
import Langlands.Endoscopy.CoTempered.RationalCasselmanProof

/-! # Connected charts for the intersection of a classical parabolic with a component -/

noncomputable section
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.CoTempered
open GroupScheme Aubert.General Aubert.General.RationalPointFamily SmoothRep WeylBranchPieces

universe u v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    {E : Type u} [Field E] [TopologicalSpace E] [Algebra F E] {P : Subgroup G}

open Aubert.General.RepresentedParabolic in
/-- Rational point images and a conjugate standard triple for a cut, allowing
arbitrary standard type. In particular the complement can consist of both
terminal nodes of a split even special orthogonal group. -/
structure ClassicalLevi.CutData (L : ClassicalLevi E P) (D : RationalRealization F G) where
  Q : GroupScheme (Spec (CommRingCat.of F))
  M : GroupScheme (Spec (CommRingCat.of F))
  U : GroupScheme (Spec (CommRingCat.of F))
  A : CommGroupScheme (Spec (CommRingCat.of F))
  p : Q ⟶ D.chart.G
  l : M ⟶ Q
  r : U ⟶ Q
  a : A.toGrp ⟶ M
  hp : IsParabolicSubgroup p
  hl : IsRationalLeviSubgroup l
  hr : LeviSubgroup.IsGeometricUnipotentRadical r
  hmul : IsIso (subgroupMultiplication l r)
  ha : IsSplitComponent a
  pointP : ∀ y, y ∈ pointImage p ↔ D.equiv y ∈ P
  pointM : ∀ y, y ∈ pointImage (l ≫ p) ↔ D.equiv y ∈ L.M
  pointU : ∀ y, y ∈ pointImage (r ≫ p) ↔ D.equiv y ∈ L.U
  c : cocharacterLattice A
  scalar : ∀ t : Fˣ, L.equiv (GroupTransport.subgroupEquiv D.equiv pointM
    (splitComponentPointsMap (l ≫ p) a (CocharacterUniformizer.cocharacterPoints F A c t))) =
      (GeneralLinear.scalar (Units.map (algebraMap F E : F →* E) t), 1)
  orientation : SubgroupFunctor.range (r ≫ p) =
    Dynamic.unipotent (CommGroupScheme.groupHom c ≫ a ≫ l ≫ p)
  J : Finset D.chart.Roots
  x : D.chart.X
  standardP : ∀ y, y ∈ parabolic D.chart.i D.chart.ν J ↔ D.conjugated x y ∈ P
  standardM : ∀ y, y ∈ levi D.chart.i D.chart.ν J ↔ D.conjugated x y ∈ L.M
  standardU : ∀ y, y ∈ unipotent D.chart.i D.chart.ν J ↔ D.conjugated x y ∈ L.U

variable {L : ClassicalLevi E P} {D : RationalRealization F G}

/-- Ordinary maximal charts can be used without the coatom certificate. -/
abbrev ClassicalLevi.RationalData.toCutData (R : L.RationalData D) : L.CutData D :=
  { R with }

namespace ClassicalLevi.CutData
variable (R : L.CutData D)
/-- The literal Levi image with the concrete Levi coordinates. -/
abbrev pointEquiv := GroupTransport.subgroupEquiv D.equiv R.pointM

/-- The standard Levi with the coordinates transported through the chosen conjugation. -/
abbrev standardEquiv := GroupTransport.subgroupEquiv (D.conjugated R.x) R.standardM
local instance : T2Space F := BruhatTits.localField_t2Space F

abbrev pointDecomp := RepresentedParabolic.isSemidirectDecomposition_pointImage R.p R.l R.r
  R.hp.isClosedSubgroup R.hr R.hmul
abbrev pointClosed := RepresentedParabolic.isClosed_pointImage_comp R.p R.r
  R.hp.isClosedSubgroup R.hr.1.isClosedSubgroup
abbrev pointJacquet := RepresentedParabolic.jacquetFunctor.{u,v} R.p R.l R.r R.hp R.hr R.hl R.hmul
abbrev standardJacquet := jacquetFunctor.{u,v} (D.rationalDecomp R.J) (D.rationalClosed R.J)

/-- Occurrence in the literal point-image Jacquet module. -/
abbrev PointOccurs (π : SmoothRep.{0,u,v} ℂ G) (ρ : SmoothRep.{0,u,v} ℂ (GeneralLinear L.k E))
    (σ : SmoothRep.{0,u,v} ℂ L.H) : Prop :=
  let τ := (L.tensorAction ρ σ).comp R.pointEquiv.toMonoidHom
  Representation.IsIrreducible τ ∧ IsSubquotient (R.pointJacquet.obj (D.rep π)).representation τ

/-- Occurrence on the standard Levi after conjugating its coordinates. -/
abbrev StandardOccurs (π : SmoothRep.{0,u,v} ℂ G) (ρ : SmoothRep.{0,u,v} ℂ (GeneralLinear L.k E))
    (σ : SmoothRep.{0,u,v} ℂ L.H) : Prop :=
  let τ := (L.tensorAction ρ σ).comp R.standardEquiv.toMonoidHom
  Representation.IsIrreducible τ ∧ IsSubquotient (R.standardJacquet.obj (D.rep π)).representation τ

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

def pointJacquetIso : jacquetFunctor.{u,v} L.decomp L.closed ⋙ pullbackFunctor R.pointEquiv ≅
    pullbackFunctor D.equiv ⋙ R.pointJacquet :=
  GroupTransport.jacquetIso L.decomp R.pointDecomp D.equiv R.pointM R.pointU L.closed R.pointClosed

def standardJacquetIso : jacquetFunctor.{u,v} L.decomp L.closed ⋙ pullbackFunctor R.standardEquiv ≅
    pullbackFunctor D.equiv ⋙ R.standardJacquet :=
  GroupTransport.jacquetIso L.decomp (D.rationalDecomp R.J) (D.conjugated R.x)
    R.standardM R.standardU L.closed (D.rationalClosed R.J) ≪≫
  Functor.isoWhiskerRight (RationalRealization.innerNatIso D.equiv (D.conjugated R.x) R.x
    (fun _ => rfl)) R.standardJacquet


include R in
theorem finite : ParabolicFiniteLength.{u,max (u+1) v} L.decomp L.closed :=
  RationalRealization.finite_of_equiv L.decomp (D.rationalDecomp R.J) (D.conjugated R.x)
    R.standardP R.standardM R.standardU L.closed (D.rationalClosed R.J)
    (canonicalStandardParabolicFiniteLength.{u,v} D.chart.reductive D.chart.i D.chart.ν
      D.chart.maximal D.chart.generic dynamicInductionFiniteLength dynamicJacquetFiniteLength R.J)

include R in
theorem admissible (π : SmoothRep.{0,u,max (u+1) v} ℂ G) (hπ : π.HasFiniteLength) :
    ((jacquetFunctor L.decomp L.closed).obj π).IsAdmissible := by
  let W := (jacquetFunctor L.decomp L.closed).obj π
  have hl : W.HasFiniteLength := R.finite.2.2.1 π hπ
  apply (isAdmissible_comp_continuousMulEquiv_iff W.representation R.standardEquiv).mp
  exact standardLevi_isAdmissible_of_hasFiniteLength.{u,v} D.chart.i D.chart.ν
    standardCocharacter D.chart.reductive D.chart.maximal D.chart.generic
    dynamicLeviFiniteLengthAdmissible R.J (pullback R.standardEquiv W)
    (pullbackFunctor_preservesFiniteLength R.standardEquiv W hl)

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
include R in
theorem radical : Jacquet.Localization.IsLimitOfCompactSubgroups L.U := by
  let e := GroupTransport.subgroupEquiv (D.conjugated R.x) R.standardU
  intro S hS
  obtain ⟨K, hK, hSK⟩ := standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
    D.chart.i D.chart.ν standardCocharacter D.chart.reductive D.chart.maximal D.chart.generic
    R.J _ (hS.image e.symm.continuous)
  refine ⟨K.map e.toMonoidHom, hK.image e.continuous, fun y hy => ?_⟩
  exact ⟨e.symm y, hSK (Set.mem_image_of_mem _ hy), e.apply_symm_apply y⟩

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem constituent_iff {H : Type u} [Group H] [TopologicalSpace H]
    {W : Type v} [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ G W)
    (e : H ≃ₜ* G) (A : SmoothRep.{0,u,v} ℂ G) (B : SmoothRep.{0,u,v} ℂ H)
    (i : pullback e A ≅ B) :
    (τ.IsIrreducible ∧ IsSubquotient A.representation τ) ↔
      (Representation.IsIrreducible (τ.comp e.toMonoidHom) ∧
        IsSubquotient B.representation (τ.comp e.toMonoidHom)) := by
  refine and_congr (isIrreducible_comp_continuousMulEquiv_iff τ e).symm ⟨?_, ?_⟩
  · exact fun h => IsSubquotient.of_equiv_left (equivOfIso i).symm (h.comp e.toMonoidHom)
  · intro h
    have h' := IsSubquotient.of_equiv_left (equivOfIso i) h
    have ht : (τ.comp e.toMonoidHom).comp e.symm.toMonoidHom = τ := by
      ext g w
      change τ (e (e.symm g)) w = τ g w
      rw [e.apply_symm_apply]
    rw [← ht]
    exact IsSubquotient.of_comp_symm e.symm.toMulEquiv h'

variable [T2Space G] [TotallyDisconnectedSpace G]
    (π : SmoothRep.{0,u,v} ℂ G) (ρ : SmoothRep.{0,u,v} ℂ (GeneralLinear L.k E))
    (σ : SmoothRep.{0,u,v} ℂ L.H)

theorem occurs_point_iff :
    L.Occurs π ρ σ ↔ R.PointOccurs π ρ σ :=
  constituent_iff (L.tensorAction ρ σ) R.pointEquiv ((jacquetFunctor L.decomp L.closed).obj π)
    (R.pointJacquet.obj (D.rep π)) (R.pointJacquetIso.app π)

theorem occurs_standard_iff :
    L.Occurs π ρ σ ↔ R.StandardOccurs π ρ σ :=
  constituent_iff (L.tensorAction ρ σ) R.standardEquiv ((jacquetFunctor L.decomp L.closed).obj π)
    (R.standardJacquet.obj (D.rep π)) (R.standardJacquetIso.app π)

end ClassicalLevi.CutData

namespace ClassicalLevi.Component
variable [LocallyCompactSpace G] [NonarchimedeanGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {H : Subgroup G} [LocallyCompactSpace H] (C : L.Component H)

/-- The same exponent occurs on the full group exactly when some irreducible
subquotient of its restriction contributes the exponent at the intersection. -/
theorem occursTwist_iff_constituent (d : Aubert.Twisted.IndexTwo H)
    (ho : IsOpen (H : Set G)) (hM : IsClosed (L.M : Set G))
    {D : RationalRealization F H} (R : C.inside.CutData D)
    (T : LocalFieldData E) (hT : T.topology = ‹TopologicalSpace E›)
    (π : SmoothRep.{0,u,max (u+1) v} ℂ G) (hi : π.IsIrreducible)
    (A : SmoothRep.{0,u,max (u+1) v} ℂ (GeneralLinear L.k E) → Prop) (s : ℝ) :
    L.OccursTwist T π A s ↔ ∃ X : SmoothRep.{0,u,max (u+1) v} ℂ H, X.IsIrreducible ∧
      SmoothRep.IsSubquotient X (restrictSubgroup H π) ∧ C.inside.OccursTwist T X A s := by
  have hl := ComponentFunctors.length d π hi
  have hf := CutData.finite.{u,v} R
  exact (C.occursTwist_iff ho hM T hT π (hf.2.2.1 _ hl) (R.admissible _ hl) A s).trans
    (C.inside.occursTwist_iff_simple T _ hl hf.2.2.2 R.radical A s)

end ClassicalLevi.Component

/-- Geometric component data for the specified full maximal proper parabolics.
A Levi meeting only the identity component can take the entire residual group
as its subgroup. No condition on the standard type of the intersection is imposed. -/
structure ClassicalParabolics.ComponentSystem (C : ClassicalParabolics E G) (H : Subgroup G) where
  index : Aubert.Twisted.IndexTwo H
  opened : IsOpen (H : Set G)
  component : ∀ (P : Subgroup G) (hP : Maximal (fun Q => Q ∈ C.parabolic ∧ Q ≠ ⊤) P),
    (C.levi P hP).Component H
  closed : ∀ (P : Subgroup G) (hP : Maximal (fun Q => Q ∈ C.parabolic ∧ Q ≠ ⊤) P),
    IsClosed ((C.levi P hP).M : Set G)

end Langlands.Endoscopy.CoTempered
