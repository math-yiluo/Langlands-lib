import Langlands.Stabilization.Geometric.LeviLocalRadical

/-! # The normalized constant term average over the completions -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary.RationalTest
open Langlands.HaarModulus
open scoped CategoryTheory.MonObj Classical NNReal

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff component_locallyCompact GeometricTests.partTopology
  OrbitalLift.place_locallyCompact GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_secondCountable GlobalCentralTorus.domain_locallyCompact
  LeviInduction.domainMeasurable LeviInduction.domainBorel

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}

namespace GlobalLeviEmbedding.RationalParabolic.LocalIwasawa

variable {m : GlobalLeviEmbedding M G} {i : M.Index} {R : m.RationalParabolic i}
    {V : Finset (Place F)} (D : R.LocalIwasawa V) (Z : GlobalCentralTorus G)
    (hv : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)

local instance factorCompact (v : V) : CompactSpace (D.K v) :=
  isCompact_iff_compactSpace.mp (D.compact v)

local instance productCompact : CompactSpace (D.subgroup Z) :=
  isCompact_iff_compactSpace.mp (D.compact_subgroup Z)

local instance factorSecond (v : V) : SecondCountableTopology (D.K v) :=
  IsEmbedding.subtypeVal.secondCountableTopology

local instance factorBorel (v : V) : BorelSpace (D.K v) :=
  inferInstanceAs (BorelSpace ↥(D.K v))

/-- The local compact factors map into the same group used for the induction integral. -/
def compactMap (hv : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) :
    (∀ v : V, D.K v) →* D.subgroup Z := by
  let f : (∀ v : V, D.K v) →* G.ComponentPoints V (G.indices V (m.index i)) :=
    MonoidHom.pi fun v => (((G.localization v.val).component (m.index i)).fromPlacePoints.comp
      (D.K v).subtype).comp (Pi.evalMonoidHom _ v)
  have hp (x) : f x ∈ D.product := fun v _ => ⟨(x v).val,(x v).property,rfl⟩
  exact (f.codRestrict _ (fun x => D.product_height Z hv (hp x))).codRestrict _ hp

theorem compactMap_surjective : Function.Surjective (D.compactMap Z hv) := by
  intro a
  have h (v : V) : ∃ x ∈ D.K v,
      ((G.localization v.val).component (m.index i)).fromPlacePoints x = a.val.val v :=
    a.property v (Set.mem_univ v)
  choose x hx he using h
  exact ⟨fun v => ⟨x v,hx v⟩,Subtype.ext (Subtype.ext (funext he))⟩

theorem closed_compactMap : IsClosedEmbedding (D.compactMap Z hv) := by
  have hc : Continuous (D.compactMap Z hv) := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    apply IsInducing.subtypeVal.continuous_iff.mpr
    apply continuous_pi
    intro v
    exact ((G.localization v.val).component (m.index i)).continuous_fromPlacePoints.comp
      (continuous_subtype_val.comp (continuous_apply v))
  apply hc.isClosedEmbedding
  intro x y h
  funext v
  apply Subtype.ext
  apply ((G.localization v.val).component (m.index i)).placeHomeomorph.symm.injective
  exact congrArg (fun a : D.subgroup Z => a.val.val v) h

/-- Normalized Haar measure at a single compact factor. -/
def probability (v : V) : Measure (D.K v) := haarMeasure ⊤

local instance probability_haar (v : V) : (D.probability v).IsHaarMeasure :=
  isHaarMeasure_haarMeasure _

local instance probability_mass (v : V) : IsProbabilityMeasure (D.probability v) := by
  have h := haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (D.K v)))
  rw [TopologicalSpace.PositiveCompacts.coe_top] at h
  exact ⟨h⟩

theorem map_probability (dk : Measure (D.subgroup Z)) (hk : dk.IsHaarMeasure)
    (h1 : dk Set.univ = 1) : (Measure.pi D.probability).map (D.compactMap Z hv) = dk := by
  have : LocallyCompactSpace (D.subgroup Z) := (D.compact_subgroup Z).isClosed.locallyCompactSpace
  have : IsProbabilityMeasure dk := ⟨h1⟩
  have he := D.closed_compactMap Z hv
  have : IsProbabilityMeasure ((Measure.pi D.probability).map (D.compactMap Z hv)) :=
    (Measure.isProbabilityMeasure_map_iff he.continuous.measurable.aemeasurable).mpr inferInstance
  have : IsHaarMeasure ((Measure.pi D.probability).map (D.compactMap Z hv)) :=
    isHaarMeasure_map _ _ he.continuous (D.compactMap_surjective Z hv) he.tendsto_cocompact
  exact isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem integral_probability (dk : Measure (D.subgroup Z)) (hk : dk.IsHaarMeasure)
    (h1 : dk Set.univ = 1) (φ : D.subgroup Z → ℂ) :
    (∫ a, φ a ∂dk) = ∫ k, φ (D.compactMap Z hv k) ∂Measure.pi D.probability := by
  rw [← D.map_probability Z hv dk hk h1]
  exact (D.closed_compactMap Z hv).measurableEmbedding.integral_map φ

end GlobalLeviEmbedding.RationalParabolic.LocalIwasawa

namespace LeviInduction

variable {A : CoefficientCase.{u,v,w,r} F} {I : LeviInduction A}

/-- Positive half of the action modulus in the normalized average. -/
def Integration.halfModulus (D : I.Integration) (i : I.M.G.Index)
    (h : UnipotentRadicalCellsStatement.{u}) (a : I.sourceAt i) : ℂ :=
  letI := (D.factors i h).compactU
  let δ := restrictCharacter (D.factors i h).U (D.factors i h).M
    (D.factors i h).decomp.levi_le_normalizer
  ((NNReal.sqrt (δ (Integration.inclusion i a) : ℝ≥0) : ℝ) : ℂ)

variable (I) (R : ∀ i, I.embedding.RationalParabolic i)
    (K : ∀ i, (R i).LocalIwasawa A.V)
    (du : ∀ i, ∀ v : A.V, Measure (PlaceGroupPoints F (R i).U v.val))
    (hu : ∀ i v, (du i v).IsHaarMeasure)

theorem value_of_places (i : I.M.G.Index) (h : UnipotentRadicalCellsStatement.{u})
    (f : A.T.space) (a : I.sourceAt i) :
    (I.integrationOfPlaces R K du hu).value i h f a =
      (I.integrationOfPlaces R K du hu).halfModulus i h a *
        ∫ x, ∫ y, let k := ((K i).compactMap A.Z A.T.arch y).val
                  let u := ((R i).radicalMap A.Z A.V A.T.arch x).val
                  f.val ⟨A.G.indices A.V (I.embedding.index i),
                    k⁻¹ * ((Integration.inclusion i a).val * u) * k⟩
                ∂Measure.pi (K i).probability ∂Measure.pi (du i) := by
  let D := I.integrationOfPlaces R K du hu
  let φ := fun (b : (R i).radicalGroup A.Z A.V) (k : (K i).subgroup A.Z) =>
    f.val ⟨A.G.indices A.V (I.embedding.index i),
      k.val⁻¹ * ((Integration.inclusion i a).val * b.val) * k.val⟩
  change D.halfModulus i h a *
    (∫ b, ∫ k, φ b k ∂D.dk i ∂(R i).radicalHaar A.Z A.V (du i) A.T.arch) = _
  rw [(R i).integral_radicalHaar]
  refine congrArg (_ * ·) ?_
  apply integral_congr_ae
  filter_upwards with x
  exact (K i).integral_probability A.Z A.T.arch (D.dk i) (D.factors i h).haarK (D.dk_univ i)
    (φ ((R i).radicalMap A.Z A.V A.T.arch x))

end LeviInduction
end Langlands.Stabilization.Geometric
