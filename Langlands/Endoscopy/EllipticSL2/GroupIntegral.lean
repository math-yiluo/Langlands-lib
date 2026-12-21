import Langlands.Endoscopy.EllipticSL2.Haar

/-! # Relation of elliptic orbital integrals to Haar integration on the group -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance high] orbitMeasurable
attribute [local instance] orbitBorel

variable {F : Type} [NormedField F] [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))]
  {d : F} {z : Torus d} {u : Fˣ}

/-- Integrate conjugates against the ambient measure, without dividing by torus mass. -/
def groupOrbit (μ : Measure (SL(2, F))) (f : SL(2, F) → ℂ) (δ : SL(2, F)) : ℂ :=
  ∫ x, f (x⁻¹ * δ * x) ∂μ

theorem groupOrbit_isConj (μ : Measure (SL(2, F))) [μ.IsHaarMeasure] (f : SL(2, F) → ℂ)
    {δ δ' : SL(2, F)} (h : IsConj δ δ') : groupOrbit μ f δ = groupOrbit μ f δ' := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  unfold groupOrbit
  rw [← integral_mul_left_eq_self (μ := μ) (fun x => f (x⁻¹ * δ * x)) c⁻¹]
  simp only [mul_inv_rev, inv_inv, mul_assoc]

theorem quotientAverage_conjugates (δ : SL(2, F)) (dc : Measure (orbitCentralizer δ))
    [dc.IsMulRightInvariant] (f : SL(2, F) → ℂ) :
    quotientAverage (orbitCentralizer δ) dc (fun x => f (x⁻¹ * δ * x)) =
      fun q => dc.real Set.univ • twistedOrbitFunction (MonoidHom.id _) δ f q := by
  funext q
  induction q using Quotient.inductionOn with
  | _ x =>
    rw [quotientAverage_mk, twistedOrbitFunction_mk]
    have he (c : orbitCentralizer δ) : (c.val * x)⁻¹ * δ * (c.val * x) = x⁻¹ * δ * x :=
      twistedConj_left_mul (MonoidHom.id _) δ c x
    simp only [he, MonoidHom.id_apply, integral_const]

variable [ProperSpace F] [Fact (¬ IsSquare d)] [MeasurableSpace (Torus d)]
  {μ : Measure (SL(2, F))} {dt : Measure (Torus d)} {ν : OrbitMeasures z u}
  {f : SL(2, F) → ℂ}

omit [BorelSpace (SL(2, F))] [ProperSpace F] [Fact (¬ IsSquare d)] in
private theorem mass_eq (i : Bool) (dc : Measure (orbitCentralizer (orbitRep z u i)))
    (hm : Measurable (fun w : Torus d => orbitRep w u i))
    (he : dc.map Subtype.val = dt.map (fun w => orbitRep w u i)) :
    dc.real Set.univ = dt.real Set.univ := by
  have he' := congrArg (fun m : Measure (SL(2, F)) => m Set.univ) he
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, Set.preimage_univ] at he'
  exact congrArg ENNReal.toReal he'

theorem CompatibleOrbits.mass_pos (h : CompatibleOrbits μ dt ν) (hz : z.val.val.im ≠ 0) :
    0 < dt.real Set.univ := by
  obtain ⟨dc, hdc, _, hm, he, _⟩ := h.2 false
  have := isCompact_iff_compactSpace.mp (orbitCentralizer_compact hz u false)
  rw [← mass_eq false dc hm he]
  exact measureReal_univ_pos

theorem CompatibleOrbits.groupOrbit_eq (h : CompatibleOrbits μ dt ν) (hz : z.val.val.im ≠ 0)
    (hf : Continuous f) (hc : HasCompactSupport f) (i : Bool) :
    groupOrbit μ f (orbitRep z u i) = (dt.real Set.univ : ℂ) * orbitValue ν f i := by
  obtain ⟨dc, _, hr, hm, he, hw⟩ := h.2 i
  have hp := orbitRep_proper hz u i
  have hk : HasCompactSupport (fun x => f (x⁻¹ * orbitRep z u i * x)) := by
    apply HasCompactSupport.intro (hp.isCompact_preimage hc)
    intro x hx
    exact (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
  unfold groupOrbit
  rw [← hw.integral_formula (fun x => f (x⁻¹ * orbitRep z u i * x)) (hf.comp hp.continuous) hk,
    quotientAverage_conjugates,
    integral_smul, mass_eq i dc hm he, Complex.real_smul]
  rfl

theorem CompatibleOrbits.orbitValue_eq (h : CompatibleOrbits μ dt ν) (hz : z.val.val.im ≠ 0)
    (hf : Continuous f) (hc : HasCompactSupport f) (i : Bool) :
    orbitValue ν f i = groupOrbit μ f (orbitRep z u i) / (dt.real Set.univ : ℂ) := by
  rw [h.groupOrbit_eq hz hf hc, mul_comm, mul_div_cancel_right₀]
  exact_mod_cast (h.mass_pos hz).ne'

theorem CompatibleOrbits.orbitValue_isConj {z' : Torus d} {u' : Fˣ} {ν' : OrbitMeasures z' u'}
    (h : CompatibleOrbits μ dt ν) (h' : CompatibleOrbits μ dt ν') (hz : z.val.val.im ≠ 0)
    (hz' : z'.val.val.im ≠ 0) (hf : Continuous f) (hc : HasCompactSupport f) {i j : Bool}
    (he : IsConj (orbitRep z u i) (orbitRep z' u' j)) :
    orbitValue ν f i = orbitValue ν' f j := by
  have := h.1
  rw [h.orbitValue_eq hz hf hc, h'.orbitValue_eq hz' hf hc, groupOrbit_isConj μ f he]

end Langlands.Endoscopy.EllipticSL2
