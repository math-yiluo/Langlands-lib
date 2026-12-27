import Langlands.Stabilization.Geometric.UnramifiedRegularProducts
import Langlands.Stabilization.Geometric.UnramifiedQuotientClasses

/-! # Factorization of tensor orbital integrals by joint restriction of measures -/

noncomputable section
open Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration
open Langlands.TraceFormula.Ordinary.RationalTest
open MeasureTheory Topology TopologicalSpace
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open OrbitalLift
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact place_locallyCompact component_secondCountable place_secondCountable
  GeometricTests.partTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_secondCountable GlobalCentralTorus.domain_locallyCompact
  LeviInduction.domainMeasurable LeviInduction.domainBorel
  GlobalKGroup.pointBorel GlobalKGroup.points_borel GlobalKGroup.points_secondCountable

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {V S : Finset (Place F)} {i : G.Index}

namespace PlaceProjection

def includeHeight (x : Height Z i V) : G.Points V := ⟨_,x.val⟩

theorem closed_includeHeight : IsClosedEmbedding (includeHeight (Z := Z) (i := i) (V := V)) :=
  IsClosedEmbedding.sigmaMk.comp
    (OrbitalLift.closed_domain Z V (G.indices V i)).isClosedEmbedding_subtypeVal

def extendTest (f : Z.Domain V → ℂ) (p : G.Points V) : ℂ :=
  if h : p.2 ∈ Z.domain V p.1 then f ⟨p.1,⟨p.2,h⟩⟩ else 0

def originalImage {x : Height Z i V} (m : QuotientMeasure x) : Measure (G.Points V) :=
  m.image.map includeHeight

theorem originalImage_sFinite {x : Height Z i V} (m : QuotientMeasure x) :
    SFinite (originalImage m) := by
  let H := twistedCentralizer (MonoidHom.id _) x
  let := borel (LeftQuotient H)
  have : m.ν.Regular := m.regular
  have : SigmaCompactSpace (LeftQuotient H) := by
    apply isSigmaCompact_univ_iff.mp
    rw [← Set.range_eq_univ.mpr (Quotient.mk_surjective (s := QuotientGroup.rightRel H))]
    exact isSigmaCompact_range continuous_quot_mk
  have : SigmaFinite m.ν := inferInstance
  unfold originalImage QuotientMeasure.image
  infer_instance

variable [DecidableEq (Place F)] (h : V ⊆ S)

/-- The two projections on unrestricted points form a homeomorphism. -/
def splitPoints : Points i S ≃ₜ Points i V × Points i (S \ V) where
  toFun x := (part h x, part Finset.sdiff_subset x)
  invFun p := combine p.1 p.2
  left_inv := combine_part h
  right_inv p := Prod.ext (part_combine h p.1 p.2) (extra_combine p.1 p.2)
  continuous_toFun := (continuous_part h).prodMk (continuous_part Finset.sdiff_subset)
  continuous_invFun := continuous_combine

/-- Retain both component labels when restricting a height-domain point. -/
def joint (x : Height Z i S) : G.Points V × G.Points (S \ V) :=
  (⟨_,part h x.val⟩,⟨_,part Finset.sdiff_subset x.val⟩)

theorem closed_joint : IsClosedEmbedding (joint h (Z := Z) (i := i)) := by
  have hv : IsClosedEmbedding (Sigma.mk (G.indices V i) : Points i V → G.Points V) :=
    IsClosedEmbedding.sigmaMk
  have hw : IsClosedEmbedding
      (Sigma.mk (G.indices (S \ V) i) : Points i (S \ V) → G.Points (S \ V)) :=
    IsClosedEmbedding.sigmaMk
  exact (hv.prodMap hw).comp (((splitPoints h (i := i)).isClosedEmbedding).comp
    (OrbitalLift.closed_domain Z S (G.indices S i)).isClosedEmbedding_subtypeVal)

def jointImage {x : Height Z i S} (m : QuotientMeasure x) :
    Measure (G.Points V × G.Points (S \ V)) := m.image.map (joint h)

omit [DecidableEq (Place F)] in
theorem integral_original (hc : ConjugacyMeasureStatement.{u})
    {ζ : Z.Character} {T : GeometricTests ζ V} {x : Height Z i V}
    (m : QuotientMeasure x) (f : T.space) :
    (∫ a, extendTest f.val a ∂originalImage m) = OrbitalLift.value m f := by
  let := borel (LeftQuotient (twistedCentralizer (MonoidHom.id _) x))
  rw [originalImage, closed_includeHeight.measurableEmbedding.integral_map,
    QuotientMeasure.image, (m.orbit_embedding hc).integral_map]
  unfold OrbitalLift.value orbitalIntegral twistedOrbitalIntegral
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h a =>
    exact dite_eq_left (a⁻¹ * x * a).property

end PlaceProjection

namespace CoefficientCase.Enlargement

open PlaceProjection

variable [DecidableEq (Place F)] {A : CoefficientCase.{u,v,w,r} F} (Y : A.Enlargement S)
    {l : A.G.Index} {x : Height A.Z l S} {y : Height A.Z l A.V}

theorem integral_joint (hc : ConjugacyMeasureStatement.{u})
    (m : QuotientMeasure x) (f : A.T.space) (g : Y.P.tests) :
    (∫ p, extendTest f.val p.1 * g.val p.2 ∂jointImage Y.P.subset m) =
      OrbitalLift.value m (Y.P.tensor f g) := by
  let := borel (LeftQuotient (twistedCentralizer (MonoidHom.id _) x))
  rw [jointImage, (closed_joint _).measurableEmbedding.integral_map, QuotientMeasure.image,
    (m.orbit_embedding hc).integral_map]
  unfold OrbitalLift.value orbitalIntegral twistedOrbitalIntegral
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h a => exact (Y.P.tensor_apply f g ⟨_,a⁻¹ * x * a⟩).symm

theorem value_tensor_of_prod (hc : ConjugacyMeasureStatement.{u})
    (m : QuotientMeasure x) (n : QuotientMeasure y)
    (ν : Measure (A.G.Points (S \ A.V))) [SFinite ν]
    (he : jointImage Y.P.subset m = (originalImage n).prod ν)
    (f : A.T.space) (g : Y.P.tests) :
    OrbitalLift.value m (Y.P.tensor f g) =
      OrbitalLift.value n f * ∫ p, g.val p ∂ν := by
  have := originalImage_sFinite n
  rw [← Y.integral_joint hc, he, integral_prod_mul, integral_original hc n f]

/-- Normalization on one fibre of a regular stable class. The measure
on the added factor and the relative ratio are fixed throughout the fibre. -/
structure RegularFibreMeasures (δ : A.ζ.RegularStableClass S)
    (k : ↥(A.Z.semisimpleFactors (S \ A.V))) where
  added : Measure (A.G.Points (S \ A.V))
  finite : SFinite added
  ratio : ℂˣ
  product : ∀ c, Y.pairSemisimple (c,k) ∈ δ.orbits →
    ∃ (i : A.G.Index) (p : Height A.Z i S) (q : Height A.Z i A.V)
      (m : QuotientMeasure p) (n : QuotientMeasure q) (a : ℂˣ),
      Y.D.OrbitalRatio (Y.pairSemisimple (c,k)) m a ∧
      A.D.OrbitalRatio c n (a * ratio) ∧
      jointImage Y.P.subset m = (originalImage n).prod added

variable {Y} {δ : A.ζ.RegularStableClass S} {k : ↥(A.Z.semisimpleFactors (S \ A.V))}

theorem RegularFibreMeasures.factor (R : Y.RegularFibreMeasures δ k)
    (hc : ConjugacyMeasureStatement.{u}) (g : Y.P.tests) (c : A.ζ.OrbitalClass A.V)
    (h : Y.pairSemisimple (c,k) ∈ δ.orbits) (f : A.T.space) :
    Y.D.invariant (Y.D.orbital (Y.pairSemisimple (c,k))) (Y.P.tensor f g) =
      A.D.invariant (A.D.orbital c) f * ((R.ratio : ℂ) * ∫ p, g.val p ∂R.added) := by
  obtain ⟨i,p,q,m,n,a,hs,hv,he⟩ := R.product c h
  have := R.finite
  have eq := Y.value_tensor_of_prod hc m n R.added he f g
  rw [hs.value_eq,hv.value_eq,Units.val_mul] at eq
  apply mul_left_cancel₀ (Units.ne_zero a)
  rw [eq]
  ring

def regularProductsOfMeasures (Y : A.Enlargement S) (hc : ConjugacyMeasureStatement.{u})
    (M : A.Z.HeightMaps (S \ A.V)) (R : ∀ δ (k : ↥(A.Z.semisimpleFactors (S \ A.V))),
      k.val ∉ A.Z.unramifiedClasses A.V S →
      Y.RegularFibreMeasures δ k) : Y.RegularProducts :=
  Y.regularProducts M fun d t ht g =>
    ⟨_,(R d t ht).factor hc g⟩

end CoefficientCase.Enlargement

end Langlands.Stabilization.Geometric
