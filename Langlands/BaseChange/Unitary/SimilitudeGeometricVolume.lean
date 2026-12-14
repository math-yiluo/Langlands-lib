import Langlands.TraceFormula.SplitOrbitalMatching
import Langlands.Analysis.Local.EqualCovolumeHaarTransport
import Langlands.BaseChange.Unitary.SimilitudeGeometricWeights

/-! # Transport of geometric quotient volumes -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 900000

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula
open scoped ENNReal

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {X Y : Type} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]
  [IsTopologicalGroup X] [IsTopologicalGroup Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [T2Space Y] [LocallyCompactSpace Y]

private theorem transport_count_volume (Γ : Subgroup X) (Δ : Subgroup Y)
    [DiscreteTopology Δ] (e : X ≃ₜ* Y) (he : ∀ x, x ∈ Γ ↔ e x ∈ Δ)
    {μ : Measure X} {ν : Measure Y} (hμ : Measure.map e μ = ν)
    {ρ : Measure (LeftQuotient Γ)} {σ : Measure (LeftQuotient Δ)}
    (hρ : IsCompatible Γ μ Measure.count ρ) (hσ : IsCompatible Δ ν Measure.count σ) :
    ρ Set.univ = σ Set.univ := by
  have he' : Γ.map e.toMonoidHom = Δ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (he x).mp hx
    · intro hy
      refine ⟨e.symm y, (he _).mpr ?_, e.apply_symm_apply _⟩
      rwa [e.apply_symm_apply]
  let eΓ := subgroupContinuousMulEquiv e Γ Δ fun x => (he x).symm
  let eQ := Langlands.Global.LeftCosetSpace.congrHomeomorph Γ Δ e he'
  have hcount : Measure.map eΓ (Measure.count : Measure Γ) = Measure.count := by
    ext S hS
    have hm : Measurable (eΓ : Γ → Δ) := eΓ.continuous.measurable
    rw [Measure.map_apply hm hS, Measure.count_apply (hm hS), Measure.count_apply hS,
      Set.encard_preimage_of_bijective eΓ.bijective]
  have h : IsCompatible Δ ν Measure.count (Measure.map eQ ρ) := by
    have hmap := isCompatible_map_equiv e Γ Δ eΓ (fun _ => rfl) eQ (fun _ => rfl)
      μ Measure.count ρ hρ
    simpa only [hcount, hμ] using hmap
  let : IsFiniteMeasureOnCompacts (Measure.count : Measure Δ) :=
    ⟨fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  let : (Measure.count : Measure Δ).IsOpenPosMeasure :=
    ⟨fun _ _ hU => Measure.count_ne_zero hU⟩
  have hclosed : IsClosed (Δ : Set Y) := Subgroup.isClosed_of_discreteTopology
  rw [← h.unique hclosed hσ, Measure.map_apply eQ.continuous.measurable MeasurableSet.univ,
    Set.preimage_univ]

variable {Γ : Subgroup X} {Δ : Subgroup Y} {θ : X →* X} {τ : Y →* Y}
  {x : X} {y : Y} {μ : Measure X} {ν : Measure Y}

/-- A topological centralizer isomorphism carrying the Haar measure and
rational intersection preserves the volume in the trace term. -/
theorem geometric_volume_eq_of_transport
    (d : TwistedGeometricMeasures Γ θ x μ) (d' : TwistedGeometricMeasures Δ τ y ν)
    (hτ : Continuous τ) (hΔ : IsDiscrete (Δ : Set Y))
    (e : twistedCentralizer θ x ≃ₜ* twistedCentralizer τ y)
    (he : Measure.map e d.centralizer = d'.centralizer)
    (hr : ∀ z, z.val ∈ Γ ↔ (e z).val ∈ Δ) :
    d.rational Set.univ = d'.rational Set.univ := by
  let C := twistedCentralizer τ y
  let R := Δ.subgroupOf C
  have hC : IsClosed (C : Set Y) := isClosed_twistedCentralizer τ hτ y
  have hR : IsDiscrete (R : Set C) :=
    hΔ.preimage continuous_subtype_val.continuousOn Subtype.val_injective
  let : DiscreteTopology R := SetLike.isDiscrete_iff_discreteTopology.mp hR
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  exact transport_count_volume (Γ.subgroupOf (twistedCentralizer θ x)) R e hr he
    d.rational_compatible d'.rational_compatible

/-- Equality of centralizer measures suffices to identify orbital measures. -/
theorem geometric_orbital_eq_of_centralizer_eq
    (d : TwistedGeometricMeasures Δ τ y ν) (m : SimilitudeLocalOrbitalMeasures τ ν)
    (hτ : Continuous τ) (he : d.centralizer = m.centralizer y) :
    d.orbital = m.quotient y := by
  let := d.rightInvariant
  let := d.finiteOnCompacts
  let := d.openPos
  have hC := isClosed_twistedCentralizer τ hτ y
  have hm : IsCompatible (twistedCentralizer τ y) ν d.centralizer (m.quotient y) := by
    simpa only [he] using m.compatible y
  exact d.orbital_compatible.unique hC hm

/-- Complete a given orbital system to geometric measures by taking the
quotient by the discrete subgroup of the centralizer. -/
theorem exists_geometricMeasures_of_orbital [SecondCountableTopology Y]
    (m : SimilitudeLocalOrbitalMeasures τ ν) (hτ : Continuous τ) (hΔ : IsDiscrete (Δ : Set Y))
    (z : Y) : ∃ d : TwistedGeometricMeasures Δ τ z ν, d.centralizer = m.centralizer z := by
  let C := twistedCentralizer τ z
  let R := Δ.subgroupOf C
  have hC : IsClosed (C : Set Y) := isClosed_twistedCentralizer τ hτ z
  have hR : IsDiscrete (R : Set C) :=
    hΔ.preimage continuous_subtype_val.continuousOn Subtype.val_injective
  let : DiscreteTopology R := SetLike.isDiscrete_iff_discreteTopology.mp hR
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let : BorelSpace C := Subtype.borelSpace (· ∈ C)
  let : BorelSpace R := Subtype.borelSpace (· ∈ R)
  let : (Measure.count : Measure R).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete
      toIsMulLeftInvariant := inferInstance
      open_pos := fun _ _ hU => Measure.count_ne_zero hU }
  let := m.centralizerHaar z
  let := m.centralizerRightInvariant z
  let : SecondCountableTopology C := TopologicalSpace.Subtype.secondCountableTopology (C : Set Y)
  let : (m.centralizer z).Regular := regular_of_isHaarMeasure _
  obtain ⟨ρ, hρ⟩ := compatibleMeasureExists R (R.isClosed_of_isDiscrete hR)
    (m.centralizer z) Measure.count
  exact ⟨⟨m.centralizer z, m.centralizerRightInvariant z, inferInstance, inferInstance,
    m.quotient z, ρ, m.compatible z, hρ⟩, rfl⟩

section Similitudes

open NumberField Langlands.Global Langlands.Global.AdelicGroupPoints
open _root_.Algebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "X₁" => normOneSubgroup k G
local notation "Γ₁" => rationalNormOneSubgroup k G
local notation "θ₁" => (ContinuousMulEquiv.refl X₁).toMonoidHom

/-- Centralizer transport and the arithmetic weight imply the full weighted
identity for arbitrary test and stable orbital data on the fibre. -/
theorem weightedGeometricFibre_of_transport (g : RationalGroupPoints k G)
    (ref : TwistedGeometricMeasures Γ₁ θ₁ (rationalNormOne k G g) Measure.haar)
    {f : Y → ℂ} {p : Y → Prop} (r : ContributingTwistedClasses Δ τ f)
    (m : ∀ i, TwistedGeometricMeasures Δ τ (r.representative i : Y) ν)
    (a : SimilitudeStableOrbitalSum τ ν f p) (hτ : Continuous τ) (hΔ : IsDiscrete (Δ : Set Y))
    {rel : Y → Y → Prop} {w : ℝ≥0∞ → ℂ} (hw : SimilitudeFibreWeight Δ τ p rel w)
    (hc : ∀ y z : Y, p y → p z → rel y z → a.measures.value f y = a.measures.value f z)
    (ha : ∀ y, p y → ∃ e : twistedCentralizer θ₁ (rationalNormOne k G g) ≃ₜ* twistedCentralizer τ y,
      Measure.map e ref.centralizer = a.measures.centralizer y)
    (hm : ∀ i, p (r.representative i : Y) →
      SimilitudeTraceCentralizerTransport D g ref.centralizer (m i) ∧
      (m i).centralizer = a.measures.centralizer (r.representative i : Y)) :
    SimilitudeWeightedGeometricFibre D g ref.centralizer (ref.rational Set.univ)
      (w (ref.rational Set.univ)) r m a := by
  have h (i) (hi : p (r.representative i : Y)) :
      (m i).orbital = a.measures.quotient (r.representative i : Y) ∧
      (m i).rational Set.univ = ref.rational Set.univ := by
    obtain ⟨⟨e, he, hr⟩, hμ⟩ := hm i hi
    exact ⟨geometric_orbital_eq_of_centralizer_eq (m i) a.measures hτ hμ,
      (geometric_volume_eq_of_transport ref (m i) hτ hΔ e he hr).symm⟩
  exact ⟨ha, fun i hi => ⟨(hm i hi).1, (hm i hi).2, h i hi⟩, hw ν f r m a _ h hc⟩

end Similitudes

section Reference

open _root_.AlgebraicGeometry _root_.CategoryTheory Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open scoped _root_.CategoryTheory.MonObj

set_option quotPrecheck false
variable (k : Type) [Field k] [NumberField k]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)

local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "A₁" => normOneSubgroup k G
local notation "Γ₁" => rationalNormOneSubgroup k G

/-- The rational centralizer quotient at every rational point has finite
positive volume for any reference geometric measures. -/
theorem reference_volume_pos_finite (d : SimilitudeTraceNormalization k G i)
    (g : RationalGroupPoints k G)
    (ref : TwistedGeometricMeasures Γ₁ (MonoidHom.id A₁) (rationalNormOne k G g) Measure.haar) :
    0 < ref.rational Set.univ ∧ ref.rational Set.univ ≠ ⊤ := by
  let := d.finiteIndex
  let : CompactSpace (PositiveRationalQuotient k G T i) := d.compact
  let e := splitTorus.gmIso (Spec (CommRingCat.of k))
  let : CompactSpace (LeftQuotient Γ₁) :=
    (positiveQuotientHomeomorph k G T i d.injective PUnit e d.central).symm.compactSpace
  let : DiscreteTopology Γ₁ := SetLike.isDiscrete_iff_discreteTopology.mp
    (isDiscrete_rationalNormOneSubgroup k G)
  let x : Γ₁ := ⟨rationalNormOne k G g, g, rfl⟩
  let : CompactSpace (LeftQuotient ((Γ₁).subgroupOf
      (twistedCentralizer (MonoidHom.id A₁) (rationalNormOne k G g)))) :=
    compactSpace_twistedCentralizerQuotient Γ₁ (MonoidHom.id A₁) continuous_id (fun _ h => h) x
  let : ref.rational.Regular := ref.rational_compatible.regular
  exact ⟨pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr ref.rational_compatible.nonzero),
    (isCompact_univ.measure_lt_top («μ» := ref.rational)).ne⟩

end Reference

end Langlands.BaseChange.Unitary
