import Langlands.GroupScheme.Rational.SplitTorusFactorization
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.SmoothReducedBase
import Langlands.Endoscopy.Weighted.FacetChart
import Langlands.Endoscopy.Weighted.ToralConjugationProof
import Langlands.GroupScheme.Lie.RootOrbitCharacterAction
import Langlands.GroupScheme.Torus.MaximalSplitComparison
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Rational.LeviCocharacterLieWeightBasis
import Langlands.Endoscopy.Weighted.FacetRadical
import Langlands.GroupScheme.Torus.RootSupportBaseChange
import Langlands.GroupScheme.Torus.WeightRestriction
import Langlands.GroupScheme.Rational.CrossTorusLieTransport

/-! # The special torus of a chart through the chart torus

Over a separably closed field, a homomorphism from a smooth split torus into a group with a
maximal split torus factors through it as soon as this holds on rational points
(`IsMaximalSplitTorus.exists_factor_of_rationalPoints`). For a tame chart `C`, the base change
of the pinned torus to the separable closure, conjugated by the chart point, is a maximal split
torus `Chart.torusIncl` of the base-changed chart group, whose roots are the pinned images of
the roots of the subsystem (`Chart.mem_roots_torusIncl`). A split torus `a : T ⟶ C.G` over `F`
whose geometric points lie in the embedded chart torus, as in `Chart.Special`, therefore factors
after base change through the chart torus (`Chart.torusFactor`), and the chart characters
restrict to characters of `T` (`Chart.restrict`). When `a` is a maximal split torus, every
cocharacter of `T` lies in the chart apartment with the restricted pairing
(`Chart.inApartment_restrict`), and the relative roots of `a` are the nonzero restrictions of
the roots of the subsystem (`Chart.mem_relativeRoots_iff`). -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

variable {K : Type u} [Field K] [IsSepClosed K]

/-- Over a separably closed field, homomorphisms out of smooth group schemes whose values
commute on rational points commute on all points. -/
theorem commute_of_rationalPoints {B P H : GroupScheme (Spec (CommRingCat.of K))}
    [Smooth B.X.hom] [Smooth P.X.hom] [IsSeparated H.X.hom] (b : B ⟶ H) (j : P ⟶ H)
    (h : ∀ (x : RationalPoint K B.X) (y : RationalPoint K P.X),
      Commute (x ≫ b.hom.hom) (y ≫ j.hom.hom))
    (U : Over (Spec (CommRingCat.of K))) (x : U ⟶ B.X) (y : U ⟶ P.X) :
    Commute (x ≫ b.hom.hom) (y ≫ j.hom.hom) := by
  have hs : Smooth (B.X ⊗ P.X).hom := by
    change Smooth (Limits.pullback.fst B.X.hom P.X.hom ≫ B.X.hom)
    infer_instance
  have hr : IsReduced (B.X ⊗ P.X).left :=
    Langlands.AlgebraicGeometry.SmoothReducedBase.isReduced_of_smooth_over_spec (CommRingCat.of K) _ (B.X ⊗ P.X).hom
  have key : (fst B.X P.X ≫ b.hom.hom) * (snd B.X P.X ≫ j.hom.hom) =
      (snd B.X P.X ≫ j.hom.hom) * (fst B.X P.X ≫ b.hom.hom) := by
    refine hom_ext_of_denseRationalPoints
      (hasDenseRationalPoints_of_smooth_of_isSepClosed K (B.X ⊗ P.X)) fun p => ?_
    rw [MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc, ← Category.assoc]
    exact (h (p ≫ fst B.X P.X) (p ≫ snd B.X P.X)).eq
  have := congrArg (lift x y ≫ ·) key
  show (x ≫ b.hom.hom) * (y ≫ j.hom.hom) = (y ≫ j.hom.hom) * (x ≫ b.hom.hom)
  simpa only [MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc] using this

/-- Over a separably closed field, a homomorphism from a smooth split torus whose rational
points land in a maximal split torus factors through it. -/
theorem IsMaximalSplitTorus.exists_factor_of_rationalPoints
    {M B : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom M.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of K))} {j : T.toGrp ⟶ M}
    (hj : IsMaximalSplitTorus j) (hB : IsSplitTorus B) [Smooth B.X.hom]
    [Smooth T.toGrp.X.hom] (b : B ⟶ M)
    (h : ∀ x : RationalPoint K B.X, ∃ y : RationalPoint K T.toGrp.X,
      x ≫ b.hom.hom = y ≫ j.hom.hom) :
    ∃ f : B ⟶ T.toGrp, f ≫ j = b := by
  refine hj.exists_factor_of_commute hB b (commute_of_rationalPoints b j fun x y => ?_)
  obtain ⟨z, hz⟩ := h x
  rw [hz]
  change (z ≫ j.hom.hom) * (y ≫ j.hom.hom) = (y ≫ j.hom.hom) * (z ≫ j.hom.hom)
  rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]

end Langlands.GroupScheme

namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme GeometricLie Opposite
open Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} (C : Chart R P)

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "torBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

local instance chartTorus_affine {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] : IsAffineHom ((BC).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

local instance chartTorus_finiteType {G : GroupScheme (Spec (CommRingCat.of F))}
    [LocallyOfFiniteType G.X.hom] : LocallyOfFiniteType ((BC).obj G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- The chart torus over the separable closure: the base change of the pinned torus,
conjugated by the chart point. -/
def torusIncl : C.p.toSplitPinning.torus.toGrp ⟶ (BC).obj C.G :=
  C.p.toSplitPinning.inclusion ≫ (((BC).obj C.G).innerIso (sectionOver K C.g)).hom

/-- The embedded torus on geometric points is the chart torus inclusion. -/
theorem point_eq (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    C.point h = Lie.affineBaseChangeEquiv F K C.G K (h ≫ C.torusIncl.hom.hom) := by
  have e := comp_innerIso_hom ((BC).obj C.G) (sectionOver K C.g)
    ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)))
    (h ≫ C.p.toSplitPinning.inclusion.hom.hom)
  rw [show C.torusIncl.hom.hom = C.p.toSplitPinning.inclusion.hom.hom ≫
      (((BC).obj C.G).innerIso (sectionOver K C.g)).hom.hom.hom from rfl,
    ← Category.assoc, e, _root_.map_mul, _root_.map_mul, map_inv,
    affineBaseChangeEquiv_constantPoint_sectionOver]
  rfl

/-- The chart torus is a maximal split torus of the base-changed group. -/
theorem isMaximalSplitTorus_torusIncl : IsMaximalSplitTorus C.torusIncl :=
  (C.p.toSplitPinning.isMaximalTorus.isMaximalSplitTorus C.p.toSplitPinning.isSplitTorus).comp_iso _

omit [Finite k] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem sectionsCoeffEquiv_comp {G H : GroupScheme (Spec (CommRingCat.of K))}
    (z : rationalPoints G) (φ : G ⟶ H) :
    AffineWeil.sectionsCoeffEquiv K H (z ≫ φ.hom.hom) =
      AffineWeil.sectionsCoeffEquiv K G z ≫ φ.hom.hom := by
  apply Over.OverMorphism.ext
  simp only [AffineWeil.sectionsCoeffEquiv_left, Over.comp_left]
  rfl

/-- **Factorization through the chart torus.** A split torus of the chart group whose
geometric points lie in the embedded chart torus factors, after base change, through the
chart torus inclusion. -/
theorem exists_torusFactor {T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T.toGrp.X.hom] (a : T.toGrp ⟶ C.G) (hT : IsSplitTorus T.toGrp)
    (hs : ∀ s : Points K T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b) :
    ∃ f : (BC).obj T.toGrp ⟶ C.p.toSplitPinning.torus.toGrp,
      f ≫ C.torusIncl = (BC).map a := by
  have hTK : IsSplitTorus ((BC).obj T.toGrp) := hT.baseChange _
  have : Smooth ((BC).obj T.toGrp).X.hom := hTK.smooth
  have : Smooth C.p.toSplitPinning.torus.toGrp.X.hom := C.p.toSplitPinning.isSplitTorus.smooth
  refine C.isMaximalSplitTorus_torusIncl.exists_factor_of_rationalPoints hTK ((BC).map a)
    fun z => ?_
  obtain ⟨b, hb⟩ := hs (Lie.affineBaseChangeEquiv F K T.toGrp K
    (AffineWeil.sectionsCoeffEquiv K _ z))
  refine ⟨(AffineWeil.sectionsCoeffEquiv K _).symm b, ?_⟩
  apply (AffineWeil.sectionsCoeffEquiv K ((BC).obj C.G)).injective
  apply (Lie.affineBaseChangeEquiv F K C.G K).injective
  rw [sectionsCoeffEquiv_comp, sectionsCoeffEquiv_comp, MulEquiv.apply_symm_apply,
    affineBaseChangeEquiv_comp_baseChange, hb, point_eq]

/-- The roots of the chart torus are the pinned images of the roots of the subsystem. -/
theorem mem_roots_torusIncl (χ : characterLattice C.p.toSplitPinning.torus) :
    χ ∈ _root_.Langlands.GroupScheme.roots C.torusIncl ↔ ∃ x ∈ R, C.L.weight (D.datum.root x) = χ := by
  have h : C.p.toSplitPinning.inclusion ≫ (((BC).obj C.G).innerIso (sectionOver K C.g)).hom =
      CommGroupScheme.groupHom (Iso.refl C.p.toSplitPinning.torus).hom ≫ C.torusIncl :=
    (Category.id_comp _).symm
  have e1 := roots_mem_of_transport_iff (Iso.refl C.p.toSplitPinning.torus)
    (((BC).obj C.G).innerIso (sectionOver K C.g)) h χ
  have hc : characterLattice.congr (Iso.refl C.p.toSplitPinning.torus) χ = χ :=
    Category.id_comp χ
  rw [hc] at e1
  rw [e1, ← C.p.toSplitPinning.isRootDatum.2.1]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨C.L.index i, (C.L.index i).2, C.L.root i⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := C.L.index.surjective ⟨x, hx⟩
    refine ⟨i, ?_⟩
    rw [← C.L.root i, hi]

section SpecialTorus

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
  {a : T.toGrp ⟶ C.G} (ha : IsMaximalSplitTorus a)
  (hs : ∀ s : Points (SeparableClosure F) T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)

/-- The factorization of the base-changed special torus through the chart torus. -/
def torusFactorHom : (BC).obj T.toGrp ⟶ C.p.toSplitPinning.torus.toGrp :=
  (C.exists_torusFactor a ha.1.1 hs).choose

/-- The factorization followed by the chart torus is the base change of `a`. -/
theorem torusFactorHom_comp : C.torusFactorHom ha hs ≫ C.torusIncl = (BC).map a :=
  (C.exists_torusFactor a ha.1.1 hs).choose_spec

/-- The factorization as a homomorphism of commutative group schemes. -/
def torusFactor : (torBC).obj T ⟶ C.p.toSplitPinning.torus :=
  Additive.ofMul (C.torusFactorHom ha hs)

/-- A geometric point of the special torus is the embedded image of its factor. -/
theorem point_torusFactor (s : Points K T.toGrp) :
    s ≫ a.hom.hom = C.point ((Lie.affineBaseChangeEquiv F K T.toGrp K).symm s ≫
      (C.torusFactorHom ha hs).hom.hom) := by
  have hc : (C.torusFactorHom ha hs).hom.hom ≫ C.torusIncl.hom.hom = ((BC).map a).hom.hom :=
    congrArg (fun φ => φ.hom.hom) (C.torusFactorHom_comp ha hs)
  rw [point_eq, Category.assoc, hc, Lie.affineBaseChangeEquiv_target, MulEquiv.apply_symm_apply]

/-- Restriction of the chart characters to the special torus. -/
def restrict : D.X →ₗ[ℤ] characterLattice T :=
  ((characterLattice.baseChangeEquiv (algebraBaseMap F K) T ha.1.1).symm.toAddMonoidHom.comp
    ((Preadditive.leftComp _ (C.torusFactor ha hs)).comp
      C.L.weight.toLinearMap.toAddMonoidHom)).toIntLinearMap

/-- The base change of a restricted character is the chart character pulled back along the
factorization. -/
theorem baseChange_restrict (χ : D.X) :
    characterLattice.baseChange (algebraBaseMap F K) T (C.restrict ha hs χ) =
      C.torusFactor ha hs ≫ C.L.weight χ :=
  (characterLattice.baseChangeEquiv _ T ha.1.1).apply_symm_apply _

/-- On a geometric point of the special torus, a restricted character takes the value of the
chart character at the factor of the point. -/
theorem characterValue_restrict (χ : D.X) (s : Points K T.toGrp) :
    Lie.characterValue (C.restrict ha hs χ) s =
      Lie.characterValue (C.L.weight χ) ((Lie.affineBaseChangeEquiv F K T.toGrp K).symm s ≫
        (C.torusFactorHom ha hs).hom.hom) := by
  have h1 := Lie.characterValue_baseChange F (SeparableClosure F) (C.restrict ha hs χ)
    ((Lie.affineBaseChangeEquiv F K T.toGrp K).symm s)
  rw [MulEquiv.apply_symm_apply] at h1
  rw [← h1, C.baseChange_restrict ha hs]
  exact Lie.characterValue_comp _ _ _

/-- Every cocharacter of the special torus lies in the chart apartment, pairing with the
chart characters through the restriction. -/
theorem inApartment_restrict (ν : cocharacterLattice T) :
    C.InApartment (CommGroupScheme.groupHom ν ≫ a)
      (((latticePairing T).flip ν).comp (C.restrict ha hs)) := by
  intro u
  refine ⟨(Lie.affineBaseChangeEquiv F K T.toGrp K).symm
      (u ≫ (CommGroupScheme.groupHom ν).hom.hom) ≫
      (C.torusFactorHom ha hs).hom.hom, ?_, fun χ => ?_⟩
  · rw [← C.point_torusFactor ha hs]
    exact (Category.assoc _ _ _).symm
  · rw [← C.characterValue_restrict ha hs, ← Lie.characterValue_comp, LinearMap.comp_apply,
      LinearMap.flip_apply, latticePairing_apply, Gm.powerHom_gmEndEquiv]

/-- **Relative roots of the special torus.** They are the nonzero restrictions of the roots
of the subsystem. -/
theorem mem_relativeRoots_iff (ψ : characterLattice T) :
    ψ ∈ relativeRoots a ↔ ψ ≠ 0 ∧ ∃ x ∈ R, C.restrict ha hs (D.datum.root x) = ψ := by
  have hT' : IsSplitTorus ((torBC).obj T).toGrp := ha.1.1.baseChange _
  have key := mem_roots_comp_iff C.p.toSplitPinning.isSplitTorus hT' (C.torusFactor ha hs)
    C.torusIncl (characterLattice.baseChange (algebraBaseMap F K) T ψ)
  have hmap : CommGroupScheme.groupHom (C.torusFactor ha hs) ≫ C.torusIncl = (BC).map a :=
    C.torusFactorHom_comp ha hs
  rw [hmap, mem_roots_baseChange_iff C.G T ha.1.1 a ψ] at key
  rw [relativeRoots_eq_roots, key]
  have hz : characterLattice.baseChange (algebraBaseMap F K) T ψ = 0 ↔ ψ = 0 :=
    (characterLattice.baseChangeEquiv (algebraBaseMap F K) T ha.1.1).map_eq_zero_iff
  refine and_congr (not_congr hz) ⟨?_, ?_⟩
  · rintro ⟨χ, hχ, hfχ⟩
    obtain ⟨x, hx, rfl⟩ := (C.mem_roots_torusIncl χ).1 hχ
    refine ⟨x, hx, (characterLattice.baseChangeEquiv (algebraBaseMap F K) T ha.1.1).injective ?_⟩
    rw [characterLattice.baseChangeEquiv_apply, characterLattice.baseChangeEquiv_apply,
      C.baseChange_restrict ha hs, hfχ]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (C.mem_roots_torusIncl _).2 ⟨x, hx, rfl⟩, (C.baseChange_restrict ha hs _).symm⟩

end SpecialTorus

end Langlands.Endoscopy.Weighted.Facet.Chart
