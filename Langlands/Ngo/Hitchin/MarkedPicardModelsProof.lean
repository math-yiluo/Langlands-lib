import Langlands.Ngo.Hitchin.MarkedPicardModels
import Langlands.Ngo.Hitchin.PointedStratificationProof
import Langlands.Ngo.Hitchin.PointedMonodromyProof
import Langlands.Ngo.Hitchin.NeutralAffine
import Langlands.GroupScheme.RelativeIdentityComponent.SmoothProof
import Langlands.AlgebraicGeometry.SchemeFiberGeometryLoci
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Picard models from the marked split cameral formulas -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry Langlands.Topology
open Langlands.AlgebraicGeometry.EtaleFamilyComponents
open Langlands.AlgebraicGeometry.SchemeFiberGeometry

universe u v w d e f

namespace Langlands.Ngo.Hitchin
namespace MarkedPicardModelsProof

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {T C : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {P : Over X.left} {J J' : CommGroupScheme C.left}

/-- Evaluation at a varying mark commutes with passage to a test scheme. -/
private theorem test_value (a : Parameter X C A) (z : A ⟶ X) (U : Over A.left) :
    mark X (testProjection A U ≫ z) ≫ (testParameter X a U).left =
      U.hom ≫ mark X z ≫ a.left := by
  have h : mark X (testProjection A U ≫ z) ≫ ((Over.pullback X.hom).map
      (testProjection A U)).left = U.hom ≫ mark X z := by
    apply pullback.hom_ext <;> simp [mark, testProjection]
  rw [testParameter, Over.comp_left, ← Category.assoc, h, Category.assoc]

private theorem test_regular (a : Parameter X C A) (z : A ⟶ X)
    (hz : Set.range (mark X z) ⊆ (regularOpen X rs a : Set _)) (U : Over A.left) :
    regularAt X rs (testParameter X a U) (testProjection A U ≫ z) = ⊤ := by
  apply top_unique
  intro t _
  change (mark X (testProjection A U ≫ z) ≫ (testParameter X a U).left) t ∈ rs
  rw [test_value]
  exact hz ⟨U.hom t, rfl⟩

/-- Geometric connectedness at regular values survives specialization of the parameter. -/
private theorem regular_fiber (a : Parameter X C A) (J : CommGroupScheme C.left)
    [GeometricallyConnected (J.X.hom ∣_ rs)] (y : (family X A).left)
    (hy : y ∈ regularOpen X rs a) :
    GeometricallyConnected ((centralizer X J a).X.hom.fiberToSpecResidueField y) := by
  apply (geometricallyConnected_fiberBaseChange_iff (IsPullback.of_hasPullback J.X.hom a.left) y).mpr
  exact (geometricallyConnected_fiberBaseChange_iff (isPullback_morphismRestrict J.X.hom rs).flip
    ⟨a.left y, hy⟩).mp
      ((GeometricallyConnected.iff_geometricallyConnected_fiber _).mp ‹_› _)

private theorem marked_connected (a : Parameter X C A) (z : A ⟶ X)
    (hz : Set.range (mark X z) ⊆ (regularOpen X rs a : Set _))
    (J : CommGroupScheme C.left) [GeometricallyConnected (J.X.hom ∣_ rs)] :
    GeometricallyConnected (markedGroup X J a z).X.hom := by
  apply (GeometricallyConnected.iff_geometricallyConnected_fiber _).mpr
  intro s
  exact (geometricallyConnected_fiberBaseChange_iff
    (IsPullback.of_hasPullback (centralizer X J a).X.hom (mark X z)) s).mpr
      (regular_fiber X a J _ (hz ⟨s, rfl⟩))

/-- The regular mark gives a nonempty open of connected fibres on each geometric
curve, so that its relative identity component is affine. -/
private theorem neutral_affine [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (a : Parameter X C A) (z : A ⟶ X)
    (hz : Set.range (mark X z) ⊆ (regularOpen X rs a : Set _))
    [IsAffineHom J.X.hom] [GeometricallyConnected (J.X.hom ∣_ rs)]
    [GeometricallyConnected J'.X.hom] (i : J' ⟶ J)
    (hi : IsRelativeIdentityComponent J.toGrp (CommGroupScheme.groupHom i)) :
    GeometricCentralizersAffine X J' a := by
  intro p
  let U := Over.mk p.s
  let Y : Over (Spec (.of p.K)) := testCurve X A U
  let c := testParameter X a U
  let G := centralizer X J c
  have : SmoothOfRelativeDimension 1 Y.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst (p.s ≫ A.hom) X.hom))
  have : GeometricallyConnected Y.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.fst (p.s ≫ A.hom) X.hom))
  have : IsProper Y.hom := inferInstanceAs (IsProper (pullback.fst (p.s ≫ A.hom) X.hom))
  have : Smooth Y.hom := SmoothOfRelativeDimension.smooth 1 Y.hom
  have : ConnectedSpace Y.left := GeometricallyConnected.connectedSpace_of_subsingleton Y.hom
  have : IrreducibleSpace Y.left := irreducibleSpace_of_smooth_connected Y.hom
  have : AlgebraicGeometry.IsNoetherian Y.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian Y.hom
      __ := QuasiCompact.compactSpace_of_compactSpace Y.hom }
  have : IsAffineHom G.X.hom :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback J.X.hom c.left) ‹IsAffineHom J.X.hom›
  refine relativeIdentityComponent_affine (X := Y.left) ?_ G.toGrp _ (hi.baseChange c.left)
    (regularOpen X rs c) ?_ ?_
  · exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension Y.hom 1
  · let t := IsLocalRing.closedPoint p.K
    refine ⟨mark X (testProjection A U ≫ z) t, ?_⟩
    change t ∈ regularAt X rs (testParameter X a U) (testProjection A U ≫ z)
    rw [test_regular X a z hz U]
    trivial
  · intro y hy
    exact @GeometricallyConnected.connectedSpace_of_subsingleton _ _
      (G.X.hom.fiberToSpecResidueField y) (regular_fiber X c J y hy) inferInstance inferInstance

variable {I : Type v} {M : Type w} [AddCommGroup M] {N : Type u} [AddCommGroup N]
  (R : RootDatum I M N) {K : Type e} [Field K]

/-- Choose the homomorphisms and retain the dual image and modification
properties of the very same choices. -/
private theorem model_of_formulas [Smooth J.X.hom] (H : RegularTorusChart rs π P J M)
    (a : Parameter X C A) (z : A ⟶ X) (b : A.left ⟶ T.left) (w : A.left ⟶ P.left)
    (ha : GeometricCentralizersAffine X J a)
    (hc : GeometricallyConnected (markedGroup X J a z).X.hom)
    (hr : Nonempty (RigidifiedRepresentation X J a z))
    {G : Type d} [Group G] (l : A.left → Subgroup G × Subgroup G)
    (V : Subgroup G × Subgroup G → Set (Multiplicative N →* Kˣ))
    (h : ∀ p : Geometric A.left, let U := Over.mk p.s
      SinglePicardFormula X R H (s := p.s ≫ A.hom) (testParameter X a U)
        (testProjection A U ≫ z) (p.s ≫ b) (p.s ≫ w) (V (l (p.s (IsLocalRing.closedPoint p.K))))) :
    ∃ E : PicardModel X rs π P a z b w R J, E.chart = H ∧ HasDualImage (A := A) l E.q V := by
  have hf (p : Geometric A.left) := @h p (ha p)
  choose q hq using hf
  exact ⟨⟨H, ha, hc, hr, q, fun p => (hq p).2.2⟩, rfl, fun p => ⟨(hq p).1, (hq p).2.1⟩⟩

/-- Evaluate the geometric split-cover formulas with precisely the test lifts used
by the modification condition of a Picard model. -/
private theorem models_of_monodromy [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (a : Parameter X C A) (x : Over.mk (𝟙 B) ⟶ X)
    [Smooth J.X.hom] [Smooth J'.X.hom] [IsAffineHom J.X.hom]
    [GeometricallyConnected (J.X.hom ∣_ rs)] (i : J' ⟶ J)
    (hi : IsRelativeIdentityComponent J.toGrp (CommGroupScheme.groupHom i))
    (H : RegularTorusChart rs π P J M) (H' : RegularTorusChart rs π P J' M)
    {W : Type d} [Group W] {D : Type f} [Group D] {φ : D →* MulAut W}
    {L : GroupScheme X.left} {F : DeckSections P L φ} {σ : SchemeAction L T}
    {hπ : σ.IsInvariant π} {ρ : Representation ℤ (SemidirectProduct W D φ) N}
    {W₀ : (Multiplicative N →* Kˣ) → Subgroup (SemidirectProduct W D φ)}
    (hf : SplitPicardFormulas X R H F σ hπ H' ρ W₀)
    (hrep : let c := pointedParameter X rs a π x
            let z := fixedMark X x (pointedSpace X rs a π x)
            Nonempty (RigidifiedRepresentation X J c z) ∧ Nonempty (RigidifiedRepresentation X J' c z))
    (r : B ⟶ P.left) (hr : r ≫ P.hom = x.left)
    (S : FrontierStratification (pointedSpace X rs a π x).left)
    (l : S.Index → Subgroup (SemidirectProduct W D φ) × Subgroup (SemidirectProduct W D φ))
    (hl : IsPointedMonodromy X rs a π x F σ hπ r S l) :
    ∃ E : MarkedPicardModels X rs a π P J J' R ρ W₀ x,
      E.r = r ∧ E.strata = S ∧ E.full.chart = H ∧ E.neutral.chart = H' ∧
        IsPointedMonodromy X rs a π x F σ hπ r E.strata E.label := by
  let A' := pointedSpace X rs a π x
  let c := pointedParameter X rs a π x
  let z := fixedMark X x A'
  let b := pointedToralLift X rs a π x
  let w := A'.hom ≫ r
  obtain ⟨hb, hz⟩ := MarkedSplitCameralProof.pointed_value X rs a π x
  have toral (p : Geometric A'.left) : (p.s ≫ b) ≫ π.left =
      mark X (testProjection A' (Over.mk p.s) ≫ z) ≫ (testParameter X c (Over.mk p.s)).left := by
    rw [Category.assoc, test_value, hb]
    rfl
  have frame (p : Geometric A'.left) : (p.s ≫ w) ≫ P.hom =
      (testProjection A' (Over.mk p.s) ≫ z).left := by
    rw [Category.assoc, show w = A'.hom ≫ r from rfl, Category.assoc, hr]
    rfl
  have pair (p : Geometric A'.left) : IsSplitCameralPair X π F σ hπ
      (testParameter X c (Over.mk p.s)) (p.s ≫ b) (p.s ≫ w)
      (l (S.label (p.s (IsLocalRing.closedPoint p.K)))) := by
    rw [show w = A'.hom ≫ r from rfl, ← Category.assoc p.s A'.hom r]
    exact hl.geometric p.K (p.s ≫ A'.hom) (testProjection A' (Over.mk p.s))
  have formulas (p : Geometric A'.left) := hf p.K (p.s ≫ A'.hom)
    (testParameter X c (Over.mk p.s)) (testProjection A' (Over.mk p.s) ≫ z)
    (p.s ≫ b) (p.s ≫ w) (test_regular X c z hz _) (toral p) (frame p) _ (pair p)
  have ha : GeometricCentralizersAffine X J c := fun p =>
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback J.X.hom (testParameter X c (Over.mk p.s)).left) ‹_›
  obtain ⟨_, _, hj, _, hconn⟩ := RelativeIdentityComponent.smoothStructure.1 C.left J.toGrp
    ‹Smooth J.X.hom›
  have : GeometricallyConnected J'.X.hom := hi.geometricallyConnected hj
  have hc' : GeometricallyConnected (markedGroup X J' c z).X.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd (pullback.snd J'.X.hom c.left) (mark X z)))
  obtain ⟨E, he, hdual⟩ := model_of_formulas X R H c z b w ha (marked_connected X c z hz J)
    hrep.1 (l ∘ S.label) (componentDualPoints ρ W₀) (fun p => (formulas p).1)
  obtain ⟨E', he', hdual'⟩ := model_of_formulas X R H' c z b w (neutral_affine X c z hz i hi)
    hc' hrep.2 (l ∘ S.label) (fun Q =>
      (Local.fixedDualPoints (ρ.comp Q.2.subtype) K : Set (Multiplicative N →* Kˣ)))
    (fun p => (formulas p).2)
  exact ⟨⟨r, hr, S, l, hl.monotone, E, E', hdual, hdual'⟩, rfl, rfl, he, he', hl⟩

end MarkedPicardModelsProof
open MarkedPicardModelsProof

/-- One universal normalization supports the two marked models for every rational
mark, splitting frame and radicial stratification. -/
theorem markedPicardModels : MarkedPicardModelsStatement.{u,v,w,d,e,f} := by
  intro k _ _ X _ _ hproj A _ _ T C π _ _ _ rs _ L _ _ σ hπ hσ
    W _ _ D _ _ φ P _ _ _ F hF hW a J J' _ _ _ _ i hi I M _ N _ R H H' ρ K _ W₀ hf hrep
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨_, Y, p, U, hU, _⟩ :=
    cameralNormalizationRepresentability k X hproj A T C π rs L σ hπ a
  refine ⟨Y, p, U, hU, ?_⟩
  intro x
  have hs := pointedStratification k X hproj A T C π rs L σ hπ a (fixedMark X x A) Y p U hU
  refine ⟨hs.2.2.2.2.1, ?_⟩
  intro r hr S
  obtain ⟨l, hl, _⟩ := pointedMonodromy k X hproj A T C π rs L σ hπ hσ W D φ P F hF hW
    a x r hr Y p U hU S
  have : IsProper X.hom := hproj.isProper
  exact models_of_monodromy X R a x i hi H H' hf (hrep x) r hr S.strata l hl

end Langlands.Ngo.Hitchin
