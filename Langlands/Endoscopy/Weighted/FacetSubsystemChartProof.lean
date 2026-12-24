import Langlands.Endoscopy.Weighted.FacetSubsystem
import Langlands.Endoscopy.Weighted.FacetSubsystemPlacement
import Langlands.Endoscopy.Weighted.FacetSplitTorusFactor
import Langlands.GroupScheme.Rational.SmoothMaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Reductive.RootPinningFromSplitTorus
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.AlgebraicGeometry.AlgebraicSpace.ReducedClosedSubspaceProof
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.AlgebraicGeometry.SmoothReducedBase
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction

/-! # A chart on a same-torus reductive subgroup -/

noncomputable section

universe i x y r u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

variable {K : Type u} [Field K] [IsSepClosed K]

/-- Over a separably closed field, a homomorphism out of a smooth group scheme factors
through a closed subgroup as soon as its rational points do. -/
theorem exists_factor_of_rationalPoints_of_isSepClosed
    {T M G : GroupScheme (Spec (CommRingCat.of K))} [Smooth T.X.hom]
    (i : T ⟶ G) {j : M ⟶ G} (hj : IsClosedSubgroup j)
    (h : ∀ x : RationalPoint K T.X, ∃ y : RationalPoint K M.X,
      y ≫ j.hom.hom = x ≫ i.hom.hom) :
    ∃ a : T ⟶ M, a ≫ j = i := by
  have : IsReduced T.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedBase.isReduced_of_smooth_over_spec
      (CommRingCat.of K) _ T.X.hom
  have : IsClosedImmersion j.hom.hom.left := hj
  have hcl : IsClosed (i.hom.hom.left ⁻¹' Set.range j.hom.hom.left) :=
    j.hom.hom.left.isClosedEmbedding.isClosed_range.preimage i.hom.hom.left.continuous
  have hsub : (⋃ p : RationalPoint K T.X, Set.range p.left) ⊆
      i.hom.hom.left ⁻¹' Set.range j.hom.hom.left := by
    intro z hz
    obtain ⟨p, q, rfl⟩ := Set.mem_iUnion.mp hz
    obtain ⟨y, hy⟩ := h p
    refine ⟨y.left q, ?_⟩
    change (y ≫ j.hom.hom).left q = (p ≫ i.hom.hom).left q
    rw [hy]
  have hall := closure_minimal hsub hcl
  rw [(hasDenseRationalPoints_of_smooth_of_isSepClosed K T.X).closure_eq] at hall
  obtain ⟨b, hb⟩ :=
    Langlands.AlgebraicGeometry.AlgebraicSpace.ReducedClosedSubspace.exists_lift_isClosedImmersion_over
      j.hom.hom i.hom.hom (by rintro _ ⟨z, rfl⟩; exact hall (Set.mem_univ z))
  have hr : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨Over.mono_of_mono_left _, rfl⟩
  have hle : SubgroupFunctor.range i ≤ SubgroupFunctor.range j := by
    rintro U x ⟨y, rfl⟩
    refine ⟨y ≫ b, ?_⟩
    change (y ≫ b) ≫ j.hom.hom = y ≫ i.hom.hom
    rw [Category.assoc, hb]
  exact ⟨hr.factorHom i hle, SubgroupFunctor.IsRepresentedBy.factorHom_comp _ _ _⟩

end Langlands.GroupScheme

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie Nonstandard

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

section Pinning

variable {F : Type u} [Field F]

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)

/-- Every connected reductive group over `F` carries a Galois pinning datum split over the
separable closure: a maximal torus over `F`, a reduced root datum of its base change, a base,
and simple root vectors. -/
theorem exists_galoisPinningData {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    (hH : IsConnectedReductive H) : Nonempty (GaloisPinningData F K H) := by
  have := hH.smooth
  obtain ⟨T, i, hi⟩ := maximalTorusExistence F H
  let r : IsConnectedReductive ((BC).obj H) := hH.baseChange_fieldPoint (algebraBaseMap F K)
  have hiK := (maximalTorusBaseChange F K H T i hi.1 hi.2.1).1 hi
  have ht := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) T hi.1
  obtain ⟨J, _, P, hP⟩ := rootDatumExistence K _ r _ ht _ hiK
  have : P.IsReduced := hP.2
  exact ⟨{ torus := T
           inclusion := i
           isConnectedReductive := r
           isSplitTorus := ht
           isMaximalTorus := hiK
           rootIndex := J
           rootDatum := P
           isRootDatum := hP.1
           isReduced := hP.2
           base := Langlands.LinearAlgebra.RootDatumBase.base P
           pinning := RootPinning.ofSplitMaximalTorus r ht _ hiK P hP.1 _ }⟩

end Pinning

namespace Chart

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
attribute [local instance] Facet.affineBaseChange

omit [Finite k] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem sectionsCoeffEquiv_comp' {G H : GroupScheme (Spec (CommRingCat.of K))}
    (z : rationalPoints G) (φ : G ⟶ H) :
    AffineWeil.sectionsCoeffEquiv K H (z ≫ φ.hom.hom) =
      AffineWeil.sectionsCoeffEquiv K G z ≫ φ.hom.hom := by
  apply Over.OverMorphism.ext
  simp only [AffineWeil.sectionsCoeffEquiv_left, Over.comp_left]

/-- The chart torus over the separable closure factors through the base change of the
subgroup. -/
theorem Subsystem.exists_torusLift {j : H ⟶ C.G} (h : C.Subsystem S j) :
    ∃ f : C.p.toSplitPinning.torus.toGrp ⟶ (BC).obj H, f ≫ (BC).map j = C.torusIncl := by
  have : Smooth C.p.toSplitPinning.torus.toGrp.X.hom := C.p.toSplitPinning.isSplitTorus.smooth
  refine exists_factor_of_rationalPoints_of_isSepClosed C.torusIncl
    (h.closed.baseChange (algebraBaseMap F K)) fun z => ?_
  obtain ⟨b, hb⟩ := h.torus (AffineWeil.sectionsCoeffEquiv K _ z)
  refine ⟨(AffineWeil.sectionsCoeffEquiv K _).symm ((Lie.affineBaseChangeEquiv F K H K).symm b), ?_⟩
  apply (AffineWeil.sectionsCoeffEquiv K ((BC).obj C.G)).injective
  apply (Lie.affineBaseChangeEquiv F K C.G K).injective
  rw [sectionsCoeffEquiv_comp', sectionsCoeffEquiv_comp', MulEquiv.apply_symm_apply,
    affineBaseChangeEquiv_comp_baseChange, MulEquiv.apply_symm_apply, hb, point_eq]

/-- A same-torus reductive subgroup admits a placement of the chart torus: a Galois pinning
on the subgroup together with a geometric point conjugating its torus onto the chart torus. -/
theorem Subsystem.exists_placement {j : H ⟶ C.G} (h : C.Subsystem S j) : Nonempty (C.Placement j) := by
  obtain ⟨f, hf⟩ := h.exists_torusLift
  obtain ⟨p⟩ := exists_galoisPinningData h.reductive
  have r := p.isConnectedReductive
  have := r.smooth
  have := r.connectedSpace
  have hmax : IsMaximalTorus (f ≫ (BC).map j) := by
    rw [hf]
    exact C.p.toSplitPinning.isMaximalTorus.comp_iso _
  have hf' : IsMaximalSplitTorus f :=
    (IsMaximalTorus.of_comp (h.closed.baseChange (algebraBaseMap F K)) hmax).isMaximalSplitTorus
      C.p.toSplitPinning.isSplitTorus
  have hp : IsMaximalSplitTorus p.toSplitPinning.inclusion :=
    p.toSplitPinning.isMaximalTorus.isMaximalSplitTorus p.toSplitPinning.isSplitTorus
  obtain ⟨z, e, hz⟩ := smoothMaximalSplitTorusConjugacy K ((BC).obj H) _ _
    p.toSplitPinning.inclusion f hp hf'
  refine ⟨⟨p, Lie.affineBaseChangeEquiv F K H K (AffineWeil.sectionsCoeffEquiv K _ z),
    CommGroupScheme.isoOfGroupIso e.symm, ?_⟩⟩
  have hs : sectionOver K (Lie.affineBaseChangeEquiv F K H K
      (AffineWeil.sectionsCoeffEquiv K _ z)) = z := by
    simp [sectionOver]
  rw [hs, ← Category.assoc p.toSplitPinning.inclusion, hz]
  change e.inv ≫ (e.hom ≫ f) ≫ (BC).map j = C.torusIncl
  rw [Category.assoc, Iso.inv_hom_id_assoc, hf]

end Chart

/-- **Charts on same-torus subgroups.** For a chart `C` and a closed connected reductive
subgroup `j : H ⟶ C.G` passing the test `Chart.Subsystem` for `S`, there is a chart on `H`
itself that restricts `C` along `j`. -/
theorem subsystemChart : SubsystemChartStatement.{i,x,y,r,u} := by
  intro D R S k _ _ F _ _ _ _ A B P C t _ H _ j h
  obtain ⟨b⟩ := h.exists_placement
  refine ⟨b.chart h, Iso.refl _, ?_⟩
  simpa only [Iso.refl_hom, Category.id_comp] using b.restricts h

end Langlands.Endoscopy.Weighted.Facet
