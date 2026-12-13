import Langlands.Covering.KazhdanPatterson.CoverLocalMass

/-! # From orbital masses to local character values -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverInduced

open MeasureTheory Measure HarmonicAnalysis BaseChange JacquetLanglands ClosedSemidirect
open BaseChange.TwistedLocalDescent

universe u v

attribute [local instance] subgroupMeas subgroupBorel subgroupSC

variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [LocallyCompactSpace E] [SecondCountableTopology E] [TotallyDisconnectedSpace E]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The local mass of each class multiplies the inducing character at its lifted representative. -/
theorem induced_value (T : Triple E) (hp : Continuous T.projection)
    [LocallyCompactSpace T.M] [LocallyCompactSpace T.P]
    (K : Subgroup E) (hK : IsCompact (K : Set E)) (ho : IsOpen (K : Set E))
    (hi : ∀ x : E, ∃ p ∈ T.P, ∃ k ∈ K, x = p * k)
    {τ : Representation ℂ T.M V} (hτ : IsAdmissible τ)
    {ρ : Representation ℂ T.P V} (hρ : IsAdmissible ρ)
    (hπ : IsAdmissible (Induction.smoothInduced T.P ρ))
    (δ : T.P → ℝ) (hδ : IsLocallyConstant fun p => (δ p : ℂ))
    (hact : ∀ p v, ρ p v = (δ p : ℂ) • τ (T.projection p) v)
    (x : E) {l : ℕ} (t : Fin l → E) (d : Fin l → T.M) (hd : ∀ j, (d j : E) = (t j)⁻¹ * x * t j)
    (a w : Fin l → ℂ) (ha : ∀ j, HasCharacterValue τ hτ (d j) (a j))
    (hmass : letI : MeasurableSpace E := borel E
      ∀ (μ : Measure E) [μ.IsHaarMeasure] (ν : Measure T.P) [ν.IsHaarMeasure]
        (κ : Measure K) [κ.IsHaarMeasure] [IsProbabilityMeasure κ],
        μ K = 1 → ν {p | (p : E) ∈ K} = 1 →
        ∃ (Q : Fin l → Set T.P) (U : Set E),
          (∀ j, IsOpen (Q j)) ∧ (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧
          (∀ k : E, ∀ p : T.P, (p : E) = k * x * k⁻¹ → ∃ j, p ∈ Q j ∧ k * t j ∈ T.P) ∧
          IsOpen U ∧ x ∈ U ∧ ∀ j, ∀ f : SchwartzBruhat E, Function.support f ⊆ U →
            (∫ k : K, twistedOrbitalKernel (MonoidHom.id _) ν (Q j) δ f k ∂κ) =
              w j * ∫ y, f y ∂μ) :
    HasCharacterValue (Induction.smoothInduced T.P ρ) hπ x (∑ j, w j * a j) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨μ,ν,κ,hμ,hν,hκ,hκ1,hμ1,hν1,hfac⟩ := normalized_factorization T.P K T.closed_P hK ho hi
  obtain ⟨Q,U,hQo,hQd,hQ,hUo,hxU,hw⟩ := hmass μ ν κ hμ1 hν1
  let μM : Measure T.M := haar
  have : μM.IsHaarMeasure := by unfold μM; infer_instance
  have hA (y : T.M) : (1 : Module.End ℂ V) ∘ₗ τ y = τ (MonoidHom.id T.M y) ∘ₗ 1 := rfl
  choose L hLo hdL hL using fun j =>
    ((hasTwistedCharacterValue_one_iff _ _ _ _).mpr (ha j)).exists_saturation hA μM
  let S (j : Fin l) := twistedConjugacySaturation (MonoidHom.id T.M) (L j)
  have hSo (j : Fin l) : IsOpen (S j) := isOpen_twistedConjugacySaturation _ (hLo j)
  let W := ⋃ j, Q j ∩ T.projection ⁻¹' S j
  have hWo : IsOpen W := isOpen_iUnion fun j => (hQo j).inter ((hSo j).preimage hp)
  obtain ⟨U',hU'o,hxU',hU'⟩ := exists_nhds_forall_proj_mem id continuous_id hK T.P T.closed_P
    id continuous_id hWo x (by
      intro k _ h
      let p : T.P := ⟨k * x * k⁻¹, h⟩
      obtain ⟨j,hj,hk⟩ := hQ k p rfl
      refine Set.mem_iUnion.mpr ⟨j,hj,?_⟩
      let y : T.P := ⟨k * t j,hk⟩
      have he : p = y * T.sectionM (d j) * y⁻¹ := by
        apply Subtype.ext
        change k * x * k⁻¹ = k * t j * (d j : E) * (k * t j)⁻¹
        rw [hd]; group
      change T.projection p ∈ S j
      rw [he, map_mul, map_mul, map_inv, T.projection_sectionM]
      exact twistedConj_mem_twistedConjugacySaturation _ (hdL j) (T.projection y))
  apply (hasTwistedCharacterValue_one_iff _ _ _ _).mp
  apply hasTwistedCharacterValue_of_hasLocalValue
  refine ⟨μ,hμ,U ∩ U',hUo.inter hU'o,⟨hxU,hxU'⟩,fun f hf => ?_⟩
  rw [twistedDistribution_one, trace_windows T hp K μ ν κ μM hfac hτ hρ hπ δ hδ hact S a
    (fun j ψ hψ => by rw [← twistedDistribution_one]; exact hL j ψ hψ) Q hQo hQd f
    (fun k p h => Set.mem_iUnion.mp (hU' k k.property p (hf h).2)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hw j f (fun y hy => (hf hy).1)]
  ring

end Langlands.KazhdanPatterson.CoverInduced
