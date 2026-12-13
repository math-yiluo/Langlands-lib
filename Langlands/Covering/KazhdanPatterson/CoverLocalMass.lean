import Langlands.Covering.KazhdanPatterson.CoverLinearMass

/-! # Local masses for a finite central cover -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverInduced

open MeasureTheory Measure HarmonicAnalysis BaseChange GeneralLinear JacquetLanglands
open BaseChange.TwistedVanDijk BaseChange.TwistedLocalDescent

universe u

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  parabolic_secondCountable parabolic_locallyCompact integralGL_compactSpace integralGL_secondCountable

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n)
  {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (q : E →* GeneralLinear n F)

/-- Lift the class detection and mass identities simultaneously. -/
theorem cover_mass (hq : IsProperMap q) (ho : IsOpenMap q) (hs : Function.Surjective q)
    [Finite q.ker] (hz : q.ker ≤ Subgroup.center E)
    {γ : GeneralLinear n F} (hγ : IsRegularSemisimple γ) {l : ℕ}
    {m : Fin l → B.Levi F} (hm : IsLeviClassSystem B γ m)
    (g : Fin l → GeneralLinear n F) (hg : ∀ j, (g j)⁻¹ * γ * g j = B.leviEmbedding F (m j))
    (x : E) (hx : q x = γ) (t : Fin l → E) (ht : ∀ j, q (t j) = g j) :
    letI : MeasurableSpace E := borel E
    letI : MeasurableSpace ((B.parabolic F).comap q) := borel _
    letI : MeasurableSpace ((integralGL F n).comap q) := borel _
    ∀ (μ : Measure E) [μ.IsHaarMeasure] (ν : Measure ((B.parabolic F).comap q)) [ν.IsHaarMeasure]
      (κ : Measure ((integralGL F n).comap q)) [κ.IsHaarMeasure] [IsProbabilityMeasure κ],
      μ ((integralGL F n).comap q) = 1 → ν {p | (p : E) ∈ (integralGL F n).comap q} = 1 →
      ∃ (Q : Fin l → Set ((B.parabolic F).comap q)) (U : Set E),
        (∀ j, IsOpen (Q j)) ∧ (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧
        (∀ k : E, ∀ p : (B.parabolic F).comap q, (p : E) = k * x * k⁻¹ →
          ∃ j, p ∈ Q j ∧ k * t j ∈ (B.parabolic F).comap q) ∧ IsOpen U ∧ x ∈ U ∧
        ∀ j, ∀ f : SchwartzBruhat E, Function.support f ⊆ U →
          (∫ k : (integralGL F n).comap q, twistedOrbitalKernel (MonoidHom.id _) ν (Q j)
            (fun p => (parabolicHalfModulusNNReal B (subProj q (B.parabolic F) p) : ℝ)) f k ∂κ) =
            relativeDiscriminantWeight B (m j) * ∫ y, f y ∂μ := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let _ : MeasurableSpace ((B.parabolic F).comap q) := borel _
  have _ : BorelSpace ((B.parabolic F).comap q) := ⟨rfl⟩
  let _ : MeasurableSpace ((integralGL F n).comap q) := borel _
  have _ : BorelSpace ((integralGL F n).comap q) := ⟨rfl⟩
  intro μ _ ν _ κ _ _ hμ hν
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have hc := hq.continuous
  have hK := isOpen_integralGL (E := F) n
  have hp := B.isClosed_parabolic F
  have hP := continuous_subProj q hc (B.parabolic F)
  have := isHaarMeasure_map μ q hc hs (isProperMap_iff_tendsto_cocompact.mp hq).2
  have := haar_subProj q hq hs (B.parabolic F) hp ν
  have := haar_subProj q hq hs (integralGL F n) (isCompact_integralGL n).isClosed κ
  have hν' : IsOpen {p : B.parabolic F | (p : GeneralLinear n F) ∈ integralGL F n} :=
    hK.preimage continuous_subtype_val
  obtain ⟨S,V,hSo,hSd,hclass,hVo,hγV,hmass⟩ := linear_mass B hγ hm g hg (μ.map q)
    (ν.map (subProj q (B.parabolic F))) (κ.map (subProj q (integralGL F n)))
    (by rw [Measure.map_apply hc.measurable hK.measurableSet]; exact hμ)
    (by rw [Measure.map_apply hP.measurable hν'.measurableSet]; exact hν)
  let R (j : Fin l) := {p : B.parabolic F | B.leviProjection F p ∈ S j}
  have hRo (j : Fin l) : IsOpen (R j) := (hSo j).preimage (B.leviProjectionContinuous F).continuous
  refine ⟨fun j => subProj q (B.parabolic F) ⁻¹' R j, q ⁻¹' V, fun j => (hRo j).preimage hP,
    fun i j h => (hSd i j h).preimage (B.leviProjection F ∘ subProj q (B.parabolic F)), ?_,
    hVo.preimage hc, show q x ∈ V by rwa [hx], ?_⟩
  · intro k p hp'
    obtain ⟨j,hj,hk⟩ := hclass (q k) (subProj q (B.parabolic F) p) (by
      change q p.val = _
      rw [hp', map_mul, map_mul, map_inv, hx])
    refine ⟨j,hj,?_⟩
    change q (k * t j) ∈ B.parabolic F
    rwa [map_mul, ht]
  · intro j f hf
    let _ := Fintype.ofFinite q.ker
    obtain ⟨b,hb⟩ := exists_average q hc ho hs f
    have hbV : Function.support b ⊆ V := by
      intro y hy
      obtain ⟨w,rfl⟩ := hs y
      by_contra hn
      apply hy
      rw [hb]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z _ => ?_)
      by_contra h
      have hw : q (z.val * w) ∈ V := hf h
      rw [map_mul, show q z.val = 1 from z.property, one_mul] at hw
      exact hn hw
    have hi := integral_average q hc μ Subtype.val (f.integrable μ) b.continuous.measurable hb
    have he := orbital_average q hc hz (B.parabolic F) (integralGL F n) hp ν κ (R j) (hRo j)
      (fun p => (parabolicHalfModulusNNReal B p : ℝ))
      (continuous_subtype_val.comp (continuous_parabolicHalfModulusNNReal B)) f b hb
    exact he.trans ((hmass j b hbV).trans (congrArg (_ * ·) hi))

end Langlands.KazhdanPatterson.CoverInduced
