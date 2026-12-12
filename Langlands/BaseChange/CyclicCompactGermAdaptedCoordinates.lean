import Langlands.BaseChange.CyclicCompactGermConjugation
import Langlands.BaseChange.TwistedOrbitalConjugation

/-! # Centralizer measures and germs in adapted coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear MeasureTheory QuotientIntegration TraceFormula Unramified ValuativeRel

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Measures

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- In the ambient group, the centralizer transport is ordinary conjugation. -/
theorem map_twistedCentralizer_id_conj (z k : G)
    (μ : Measure (twistedCentralizer (MonoidHom.id G) z)) :
    let e := twistedCentralizerConj (MonoidHom.id G) z k⁻¹
    (μ.map e).map Subtype.val =
      μ.map (fun s : twistedCentralizer (MonoidHom.id G) z => MulAut.conj k s.val) := by
  intro e
  have he : Measurable (⇑e) := e.continuous.measurable
  rw [Measure.map_map measurable_subtype_coe he]
  refine congrArg (fun f => μ.map f) (funext fun s => ?_)
  change (e s).val = MulAut.conj k s.val
  simp only [e, twistedCentralizerConj_apply_coe, inv_inv, MulAut.conj_apply]

variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]

/-- Compatibility of the centralizer pushforwards through a restriction map
is preserved under independent conjugations in its source and target. -/
theorem map_conjugatedRestrictionCentralizerMeasures
    (ρ : H →* G) (hρ : Measurable ρ) (z : H) (kG : G) (kH : H)
    (μG : Measure (twistedCentralizer (MonoidHom.id G) (ρ z)))
    (μH : Measure (twistedCentralizer (MonoidHom.id H) z))
    (hmap : μG.map Subtype.val =
      μH.map (fun t : twistedCentralizer (MonoidHom.id H) z => ρ t.val)) :
    let eG := twistedCentralizerConj (MonoidHom.id G) (ρ z) kG⁻¹
    let eH := twistedCentralizerConj (MonoidHom.id H) z kH⁻¹
    let ι := fun g : H => MulAut.conj kG (ρ ((MulAut.conj kH).symm g))
    (μG.map eG).map Subtype.val = (μH.map eH).map (fun s => ι s.val) := by
  intro eG eH ι
  have hcG : Measurable (MulAut.conj kG : G → G) :=
    (IsTopologicalGroup.continuous_conj kG).measurable
  have hcH : Measurable ((MulAut.conj kH).symm : H → H) := by
    change Measurable (fun g : H => kH⁻¹ * g * kH)
    exact ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hι : Measurable ι := hcG.comp (hρ.comp hcH)
  have heH : Measurable (⇑eH) := eH.continuous.measurable
  have hι' : Measurable (fun s : twistedCentralizer (MonoidHom.id H)
      (twistedConj (MonoidHom.id H) kH⁻¹ z) => ι s.val) :=
    hι.comp measurable_subtype_coe
  have hρ' : Measurable (fun t : twistedCentralizer (MonoidHom.id H) z => ρ t.val) :=
    hρ.comp measurable_subtype_coe
  rw [map_twistedCentralizer_id_conj, Measure.map_map hι' heH]
  have h := congrArg (Measure.map (MulAut.conj kG)) hmap
  rw [Measure.map_map hcG measurable_subtype_coe, Measure.map_map hcG hρ'] at h
  refine h.trans (congrArg (fun f => μH.map f) (funext fun t => ?_))
  have heval : (eH t).val = MulAut.conj kH t.val := by
    simp only [eH, twistedCentralizerConj_apply_coe, inv_inv, MulAut.conj_apply]
  change MulAut.conj kG (ρ t.val) = MulAut.conj kG (ρ ((MulAut.conj kH).symm (eH t).val))
  rw [heval, MulEquiv.symm_apply_apply]

end Measures

/-- Conjugation by a coordinate change of trivial determinant weight
preserves the compact germ expansion with the transported measures. -/
def CyclicCompactGermAdaptedCoordinatesStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p)
    {n s r b : ℕ} (hN : b * (r * s) = n) (hr : 0 < r) (hb : 0 < b)
    {π : 𝒪[F.Carrier]} (hπ : Irreducible π) (κ : F.Carrierˣ →* Circle)
    (μ : Measure (GeneralLinear n F.Carrier)) [μ.IsHaarMeasure]
    (γ k : GeneralLinear n F.Carrier),
    (∀ t ∈ glCentralizer γ, (κ.comp determinant) t = 1) →
    κ (determinant k) = 1 →
    ∀ (μT : Measure (glCentralizer γ)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
      (ν : Measure (LeftQuotient (glCentralizer γ))),
    IsCompatible (glCentralizer γ) μ μT ν →
    let θ := MonoidHom.id (GeneralLinear n F.Carrier)
    let γ' := twistedConj θ k⁻¹ γ
    let e := twistedCentralizerConj θ γ k⁻¹
    let μT' := μT.map e
    let ν' := ν.map (twistedOrbitQuotientConj θ γ k⁻¹)
    letI := isMulRightInvariant_map e μT
    IsCompatible (glCentralizer γ') μ μT' ν' ∧
    ∀ (a : ℤ) (c : F.Carrierˣ) (germs : s.Partition → ℂ),
    IsCyclicCompactGermExpansion.{u,v} F hN hr hb hπ κ μ γ ν a c germs →
    IsCyclicCompactGermExpansion.{u,v} F hN hr hb hπ κ μ γ' ν' a c germs

theorem cyclicCompactGermAdaptedCoordinates : CyclicCompactGermAdaptedCoordinatesStatement.{u,v} := by
  intro p _ F n s r b hN hr hb π hπ κ μ _ γ k hκ hk μT _ _ ν hν θ γ' e μT' ν'
  let : μT'.IsHaarMeasure := e.isHaarMeasure_map μT
  let : μT'.IsMulRightInvariant := isMulRightInvariant_map e μT
  have hν' : IsCompatible (glCentralizer γ') μ μT' ν' :=
    isCompatible_map_twistedConj θ γ k⁻¹ μT μT' μ rfl ν hν
  refine ⟨hν', fun a c germs hg => ?_⟩
  have hmap : μT'.map Subtype.val = μT.map (fun t : glCentralizer γ => k⁻¹⁻¹ * t.val * k⁻¹) := by
    rw [inv_inv]
    exact map_twistedCentralizer_id_conj γ k μT
  have hk' : κ (determinant k⁻¹) = 1 := by rw [map_inv, map_inv, hk, inv_one]
  have hg' := cyclicCompactGermConjugation.{u,v} p F hN hr hb hπ κ μ γ k⁻¹ hκ
    μT μT' ν ν' hν hν' hmap a c germs hg
  simpa only [hk', Circle.coe_one, inv_one, one_mul] using hg'

#check CyclicCompactGermAdaptedCoordinatesStatement.{u,v}

end Langlands.BaseChange
