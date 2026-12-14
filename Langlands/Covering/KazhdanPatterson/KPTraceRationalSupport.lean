import Langlands.Covering.KazhdanPatterson.KPTraceFiniteComparison
import Langlands.Covering.KazhdanPatterson.KPSimpleTraceFormulaProof

/-! # Operator traces with regular elliptic rational support -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global Filter Analysis Analysis.OperatorIdeals
open scoped Classical CompactlySupported
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Γ : Subgroup G} {σ : RationalGL K r →* G} {f : G → ℂ}
local notation "X" => RationalGL K r
local notation "θ" => ContinuousMulEquiv.refl G
local notation "Z" => twistedCentralizer (MonoidHom.id G)

/-- Only regular elliptic rational conjugacy classes meet the nonzero locus. -/
def kpTraceRationalSupport (σ : RationalGL K r →* G) (f : G → ℂ) : Prop :=
  ∀ x : X, (∃ g : G, f (g⁻¹ * σ x * g) ≠ 0) → IsRegularElliptic x

omit [IsTopologicalGroup G] in
private theorem representatives (hi : Function.Injective σ) (hΓ : σ.range = Γ)
    (p : G →* AdelicGL K r) (hp : Continuous p) (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    (hf : HasCompactSupport f) (hr : kpTraceRationalSupport σ f) :
    ∃ (m : ℕ) (γ : Fin m → X),
      (∀ j k, IsTwistedConjugate Γ (MonoidHom.id _) (σ (γ j)) (σ (γ k)) → j = k) ∧
      (∀ j, IsRegularElliptic (γ j)) ∧
      ∀ x : X, (∃ g : G, f (g⁻¹ * σ x * g) ≠ 0) →
        ∃ j, IsTwistedConjugate Γ (MonoidHom.id _) (σ (γ j)) (σ x) := by
  obtain ⟨R, hR⟩ := generalLinearCompactClassFiniteness K r (p '' tsupport f) (hf.image hp)
  let S : Set X := {x | ∃ g : G, f (g⁻¹ * σ x * g) ≠ 0}
  have hS : (ConjClasses.mk '' S).Finite := by
    refine (R.finite_toSet.image ConjClasses.mk).subset ?_
    rintro _ ⟨x, ⟨g, hg⟩, rfl⟩
    obtain ⟨a, ha, b, hb⟩ := hR x ⟨p g, _, subset_tsupport f hg, by rw [map_mul, map_mul, map_inv, hσ]⟩
    exact ⟨a, ha, ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨b, by rw [← hb]; group⟩)⟩
  let L := hS.toFinset
  let e : Fin L.card ≃ L := L.equivFin.symm
  choose a ha he using fun c : L => hS.mem_toFinset.mp c.2
  let γ := a ∘ e
  have h (j : Fin L.card) : ConjClasses.mk (γ j) = (e j).val := he (e j)
  refine ⟨_, γ, ?_, fun j => hr _ (ha (e j)), ?_⟩
  · intro j k hjk
    apply e.injective
    exact Subtype.ext (by rw [← h, ← h, kpTrace_class_eq_iff hi hΓ]; exact hjk)
  · intro x hx
    obtain ⟨j, hj⟩ := e.surjective ⟨ConjClasses.mk x, hS.mem_toFinset.mpr ⟨x, hx, rfl⟩⟩
    exact ⟨j, (kpTrace_class_eq_iff hi hΓ _ _).mp (by rw [h, hj])⟩

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [DiscreteTopology Γ]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

/-- The integrated right action on a compatible quotient is trace class with trace `t`. -/
def kpTraceOperatorTrace (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] (f : G → ℂ) (t : ℂ) : Prop :=
  ∃ (ν : Measure (LeftQuotient Γ)) (hν : IsCompatible Γ μ Measure.count ν)
      (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν),
    (∀ φ, T φ = ∫ g, f g • quotientRightRegular Γ ν hν.right_invariant g φ ∂μ) ∧
    IsTraceClass T ∧ operatorTrace T = t

set_option maxHeartbeats 1000000 in
/-- Rational elliptic support and trace class suffice for the finite expansion. -/
theorem kpTraceOperatorTrace.expansion {t : ℂ} (ht : kpTraceOperatorTrace Γ μ f t)
    (hi : Function.Injective σ) (hΓ : σ.range = Γ)
    (p : G →* AdelicGL K r) (hp : Continuous p) (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    (hgeom : ∀ x : X, IsRegularElliptic x →
      IsCompactTwistedCentralizerQuotient Γ θ (σ x) ∧ IsClosed (TwistedOrbit θ (σ x)))
    (hc : Continuous f) (hf : HasCompactSupport f) (hr : kpTraceRationalSupport σ f) :
    kpTraceFiniteExpansion Γ σ μ f t := by
  obtain ⟨m, γ, hd, he, hs⟩ := representatives hi hΓ p hp hσ hf hr
  refine ⟨m, γ, hd, he, hs, ?_⟩
  intro d
  obtain ⟨ν,hν,T,hT,htc,rfl⟩ := ht
  let δ := σ ∘ γ
  have hδ (j : Fin m) : δ j ∈ Γ := hΓ ▸ (show σ (γ j) ∈ σ.range from ⟨_, rfl⟩)
  have hg (j : Fin m) := hgeom (γ j) (he j)
  have hcover : ∀ a ∈ Γ, (∃ g : G, f (g⁻¹ * a * g) ≠ 0) →
      ∃ j, IsTwistedConjugate Γ (MonoidHom.id _) (δ j) a := by
    intro a ha
    obtain ⟨x, rfl⟩ := (show a ∈ σ.range from hΓ.symm ▸ ha)
    exact hs x
  let := leftQuotient_t2Space Γ Subgroup.isClosed_of_discreteTopology
  let := leftQuotient_locallyCompactSpace Γ
  let := hν.regular
  let π := quotientRightRegular Γ ν hν.right_invariant
  have hn := norm_quotientRightRegular_apply Γ ν hν.right_invariant
  have ha := aestronglyMeasurable_quotientRightRegular_apply Γ ν hν.right_invariant μ
  let fc : C_c(G, ℂ) := ⟨⟨f, hc⟩, hf⟩
  have hθ : ∀ x : G, θ x ∈ Γ ↔ x ∈ Γ := fun _ => Iff.rfl
  have hid : ((quotientAutomorphism Γ θ hθ).symm : LeftQuotient Γ → LeftQuotient Γ) = id := by
    funext a
    induction a using Quotient.inductionOn with
    | h x => rfl
  have hm : MeasurePreserving (quotientAutomorphism Γ θ hθ).symm ν ν := by
    rw [hid]
    exact MeasurePreserving.id ν
  have htw : (integratedIsometricAction μ π hn ha fc (hc.integrable_of_hasCompactSupport hf)).comp
      (twistOperator Γ θ hθ ν hm) = T := by
    have hid' : twistOperator Γ θ hθ ν hm = ContinuousLinearMap.id ℂ (Lp ℂ 2 ν) := by
      refine ContinuousLinearMap.ext fun φ => Lp.ext ((twistOperator_coeFn Γ θ hθ ν hm φ).trans
        (Eventually.of_forall fun a => ?_))
      rw [hid]
      rfl
    rw [hid', ContinuousLinearMap.comp_id]
    exact ContinuousLinearMap.ext fun φ => (hT φ).symm
  have hv (j : Fin m) : (d j).rational Set.univ ≠ ⊤ := by
    let : CompactSpace (LeftQuotient (Γ.subgroupOf (Z (σ (γ j))))) := (hg j).1
    let := (d j).rational_compatible.regular
    exact isCompact_univ.measure_lt_top.ne
  have ho (j : Fin m) : Integrable (twistedOrbitFunction (MonoidHom.id G) (δ j) f) (d j).orbital := by
    let := (d j).rightInvariant
    exact @twistedOrbitFunction_integrable_of_isClosed G _ _ θ (σ (γ j)) _ _ _ _ (hg j).2
      (BaseChange.leftQuotientMeasurableSpace (Z (σ (γ j)))) (BaseChange.leftQuotient_borelSpace _) (d j).orbital (d j).orbital_compatible.regular.toIsFiniteMeasureOnCompacts f hc hf
  have hsup := exists_isCompact_twistedSupport Γ θ δ (fun j => (hg j).1)
    (fun j => (hg j).2) f hf hcover
  have key := @abstractSimpleTwistedTraceFormula G _ _ _ _ _ _ _ _ μ _ _ Γ _ _ _ ν hν θ hθ
    (MeasurePreserving.id _) hm π hn ha (quotientRightRegular_coeFn Γ ν hν.right_invariant)
    fc (htw.symm ▸ htc) hsup m (fun j => ⟨δ j, hδ j⟩) hd hcover _ _ _ _
    (fun j => (d j).centralizer) (fun j => (d j).rightInvariant) (fun j => (d j).finiteOnCompacts)
    (fun j => (d j).openPos) (fun j => (d j).orbital) (fun j => (d j).rational)
    (fun j => (d j).orbital_compatible) (fun j => (d j).rational_compatible) hv ho
  rw [htw] at key
  exact key

end Langlands.KazhdanPatterson
