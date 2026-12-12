import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.Global.CompactDiscreteQuotientUnimodularityProof
import Langlands.Shimura.Unitary.HarrisClozelRationalClosedTwistedOrbit

/-! # Finite trace expansions on the compact positive rational quotient -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.BaseChange.Unitary

section GeometricMeasures

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private theorem nonempty_geometricMeasures_of_compactCentralizerQuotient
    {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] [LocallyCompactSpace Q] [PolishSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    (Γ : Subgroup Q) (hΓ : IsDiscrete (Γ : Set Q)) (θ : Q ≃ₜ* Q) (r : Q)
    [(Measure.haar : Measure Q).IsMulRightInvariant]
    (hcompact : CompactSpace (LeftQuotient (Γ.subgroupOf (twistedCentralizer θ r)))) :
    Nonempty (TwistedGeometricMeasures Γ θ.toMonoidHom r (Measure.haar : Measure Q)) := by
  let C := twistedCentralizer θ.toMonoidHom r
  let R := Γ.subgroupOf C
  have hC : IsClosed (C : Set Q) := isClosed_twistedCentralizer θ.toMonoidHom θ.continuous r
  have hR : IsDiscrete (R : Set C) :=
    hΓ.preimage continuous_subtype_val.continuousOn Subtype.val_injective
  let : DiscreteTopology R := SetLike.isDiscrete_iff_discreteTopology.mp hR
  let : BorelSpace C := Subtype.borelSpace (· ∈ C)
  let : BorelSpace R := Subtype.borelSpace (· ∈ R)
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let : PolishSpace C := hC.polishSpace
  let : SecondCountableTopology C := TopologicalSpace.Subtype.secondCountableTopology (C : Set Q)
  let : SecondCountableTopology R := TopologicalSpace.Subtype.secondCountableTopology (R : Set C)
  let haarC : Measure C := Measure.haar
  let : haarC.IsMulRightInvariant := compactDiscreteQuotientHaarRightInvariant C R hR hcompact
  let : (Measure.count : Measure R).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete
      toIsMulLeftInvariant := inferInstance
      open_pos := fun _ _ hU => Measure.count_ne_zero hU }
  obtain ⟨orbital, hOrbital⟩ := compatibleMeasureExists C hC (Measure.haar : Measure Q) haarC
  obtain ⟨rational, hRational⟩ :=
    compatibleMeasureExists R (R.isClosed_of_isDiscrete hR) haarC Measure.count
  exact ⟨⟨haarC, inferInstance, inferInstance, inferInstance, orbital, rational, hOrbital, hRational⟩⟩

end GeometricMeasures

variable (k : Type) [Field k] [NumberField k]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)

local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "A" => AdelicGroupPoints k G
local notation "A₁" => normOneSubgroup k G
local notation "Γ" => rationalNormOneSubgroup k G

set_option maxHeartbeats 1700000 in
/-- The contributing rational twisted classes provide exactly the finite
expansion on the compact similitude quotient. -/
theorem similitudeTwistedTraceExpansion_of_isTraceClass
    (d : SimilitudeTraceNormalization k G i) {τ : Aut G} (σ : SimilitudeTwistNormalization k G i τ)
    (f : C_c(A, ℂ)) (regular : A₁ → Prop)
    (hregular : ∀ q : Γ,
      (∃ x : A₁, similitudeCentralAverage k G i d f (x⁻¹ * q * normOneAut k τ x) ≠ 0) →
        regular q)
    (hclass : IsTraceClass (similitudeIntegratedAction k G i d f)) :
    SimilitudeTraceExpansion k G (normOneAut k τ) (similitudeCentralAverage k G i d f) regular
      (operatorTrace ((similitudeIntegratedAction k G i d f).comp
        (similitudeTwistAction k G i σ))) := by
  let := d.finiteIndex
  let := d.rightInvariant
  let : CompactSpace (PositiveRationalQuotient k G T i) := d.compact
  let e := splitTorus.gmIso (Spec (CommRingCat.of k))
  let : CompactSpace (LeftQuotient Γ) :=
    (positiveQuotientHomeomorph k G T i d.injective PUnit e d.central).symm.compactSpace
  have hΓ := isDiscrete_rationalNormOneSubgroup k G
  let : DiscreteTopology Γ := SetLike.isDiscrete_iff_discreteTopology.mp hΓ
  let θ := normOneAut k τ
  have hθ (q : A₁) (hq : q ∈ Γ) : θ q ∈ Γ :=
    (normOneAut_mem_rationalNormOneSubgroup_iff k τ q).mpr hq
  let fOne := similitudeCentralAverage k G i d f
  have hfOne : HasCompactSupport fOne :=
    (positiveQuotientTraceComparison k G T i d.injective PUnit e d.central f).2.1
  obtain ⟨r⟩ := nonempty_contributingTwistedClasses Γ θ.toMonoidHom θ.continuous hθ fOne hfOne
  have hClosed (s : Fin r.count) : IsClosed (TwistedOrbit θ (r.representative s : A₁)) :=
    Langlands.Shimura.HarrisClozel.isClosed_twistedOrbit_of_compactQuotient
      Γ ((Γ).isClosed_of_isDiscrete hΓ) θ hθ (r.representative s).property
  have hCompact (s : Fin r.count) :
      CompactSpace (LeftQuotient ((Γ).subgroupOf (twistedCentralizer θ (r.representative s : A₁)))) :=
    compactSpace_twistedCentralizerQuotient Γ θ.toMonoidHom θ.continuous hθ (r.representative s)
  let reps : SimilitudeTraceRepresentatives k G θ fOne regular :=
    ⟨r, fun s => hregular (r.representative s) (r.contributes s), hClosed, hCompact⟩
  refine ⟨reps, fun s => nonempty_geometricMeasures_of_compactCentralizerQuotient
    Γ hΓ θ (r.representative s) (hCompact s), ?_⟩
  dsimp only
  intro m
  let C (s : Fin r.count) := twistedCentralizer θ (r.representative s : A₁)
  let R (s : Fin r.count) := (Γ).subgroupOf (C s)
  let mC : ∀ s, MeasurableSpace (LeftQuotient (C s)) := fun s => leftQuotientMeasurableSpace (C s)
  let : ∀ s, BorelSpace (LeftQuotient (C s)) := fun s => leftQuotient_borelSpace (C s)
  let mR : ∀ s, MeasurableSpace (LeftQuotient (R s)) := fun s => leftQuotientMeasurableSpace (R s)
  let : ∀ s, BorelSpace (LeftQuotient (R s)) := fun s => leftQuotient_borelSpace (R s)
  let haarC : ∀ s, Measure (C s) := fun s => (m s).centralizer
  let : ∀ s, (haarC s).IsMulRightInvariant := fun s => (m s).rightInvariant
  let : ∀ s, IsFiniteMeasureOnCompacts (haarC s) := fun s => (m s).finiteOnCompacts
  let : ∀ s, (haarC s).IsOpenPosMeasure := fun s => (m s).openPos
  obtain ⟨_, _, hExp⟩ := groupSchemeSimpleTwistedTraceFormula k G T i d.injective PUnit e d.central
    τ σ.finiteOrder σ.fixesScalar
  have h := hExp f f.continuous f.hasCompactSupport
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) hclass
    r.count r.representative hClosed hCompact r.distinct (fun q hq' => r.covers ⟨q, hq'⟩)
    haarC (fun s => (m s).orbital) (fun s => (m s).rational)
    (fun s => (m s).orbital_compatible) (fun s => (m s).rational_compatible)
  exact ⟨fun s => ⟨h.1 s, h.2.1 s⟩, h.2.2⟩

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem normOneAut_identity :
    normOneAut k (1 : Aut G) = ContinuousMulEquiv.refl A₁ := by
  apply ContinuousMulEquiv.ext
  intro x
  exact Subtype.ext (adelicAut_one_apply k (x : A))

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem quotientAutomorphism_symm_of_eq_refl (AΓ : Subgroup A) (a : A ≃ₜ* A)
    (ha : a = ContinuousMulEquiv.refl A) (hSub : ∀ x : A, a x ∈ AΓ ↔ x ∈ AΓ) :
    (⇑(quotientAutomorphism AΓ a hSub).symm : LeftQuotient AΓ → LeftQuotient AΓ) = id := by
  subst a
  funext q
  induction q using Quotient.inductionOn with
  | _ x => rfl

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem adelicAut_identity : adelicAut k (1 : Aut G) = ContinuousMulEquiv.refl A :=
  ContinuousMulEquiv.ext (adelicAut_one_apply k)

private theorem similitudeIdentityTwist :
    SimilitudeTwistNormalization k G i (1 : Aut G) := by
  have hOrder : IsOfFinOrder (1 : Aut G) := IsOfFinOrder.one
  have hfix : i ≫ (1 : Aut G).asIso.hom = i := Category.comp_id _
  let AΓ := positiveRationalSubgroup k G T i
  let haar := positiveRationalQuotientHaarMeasure k G T i
  have hSub (x : A) : adelicAut k (1 : Aut G) x ∈ AΓ ↔ x ∈ AΓ := by
    rw [adelicAut_one_apply]
  refine ⟨hOrder, hfix, hSub, ?_⟩
  rw [quotientAutomorphism_symm_of_eq_refl k G AΓ _ (adelicAut_identity k G) hSub]
  exact MeasurePreserving.id haar

private theorem similitudeTwistAction_identity (σ : SimilitudeTwistNormalization k G i (1 : Aut G)) :
    similitudeTwistAction k G i σ =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (positiveRationalQuotientHaarMeasure k G T i)) := by
  let AΓ := positiveRationalSubgroup k G T i
  let haar := positiveRationalQuotientHaarMeasure k G T i
  have hquot := quotientAutomorphism_symm_of_eq_refl k G AΓ _ (adelicAut_identity k G)
    σ.preservesSubgroup
  refine ContinuousLinearMap.ext fun v => Lp.ext
    ((twistOperator_coeFn AΓ (adelicAut k (1 : Aut G)) σ.preservesSubgroup haar
      σ.preservesMeasure v).trans (Filter.Eventually.of_forall fun q => ?_))
  rw [hquot]
  rfl

/-- The identity twist gives the ordinary compact trace expansion. -/
theorem similitudeOrdinaryTraceExpansion_of_isTraceClass
    (d : SimilitudeTraceNormalization k G i) (f : C_c(A, ℂ)) (regular : A₁ → Prop)
    (hregular : ∀ q : Γ, (∃ x : A₁, similitudeCentralAverage k G i d f (x⁻¹ * q * x) ≠ 0) →
      regular q)
    (hclass : IsTraceClass (similitudeIntegratedAction k G i d f)) :
    SimilitudeTraceExpansion k G (ContinuousMulEquiv.refl A₁) (similitudeCentralAverage k G i d f)
      regular (operatorTrace (similitudeIntegratedAction k G i d f)) := by
  let σ := similitudeIdentityTwist k G i
  have h := similitudeTwistedTraceExpansion_of_isTraceClass k G i d σ f regular
    (by simpa only [normOneAut_identity, ContinuousMulEquiv.refl_apply] using hregular) hclass
  rwa [normOneAut_identity, similitudeTwistAction_identity, ContinuousLinearMap.comp_id] at h

end Langlands.BaseChange.Unitary
