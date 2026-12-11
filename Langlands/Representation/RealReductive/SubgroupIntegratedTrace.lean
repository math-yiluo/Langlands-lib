import Langlands.Representation.Archimedean.FiniteIndexCompressionTrace
import Langlands.Representation.RealReductive.FiniteIndexInternalSumTrace

/-! # Integrated traces on a finite-index normal subgroup -/

noncomputable section

open Langlands.Analysis.OperatorIdeals MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Conjugation by an ambient group element restricts to a homeomorphism of a normal subgroup. -/
def normalSubgroupConjugation (H : Subgroup G) [H.Normal] (g : G) : H ≃ₜ H :=
  ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)).subtype fun x => by
    change x ∈ H ↔ g * x * g⁻¹ ∈ H
    have hg : g ∈ Subgroup.normalizer (H : Set G) := by
      rw [Subgroup.normalizer_eq_top]
      exact Subgroup.mem_top g
    exact Subgroup.mem_normalizer_iff.mp hg x

@[simp] theorem normalSubgroupConjugation_coe (H : Subgroup G) [H.Normal] (g : G) (h : H) :
    (normalSubgroupConjugation H g h : G) = g * (h : G) * g⁻¹ :=
  rfl

@[simp] theorem normalSubgroupConjugation_symm_coe
    (H : Subgroup G) [H.Normal] (g : G) (h : H) :
    ((normalSubgroupConjugation H g).symm h : G) = g⁻¹ * (h : G) * g := by
  change g⁻¹ * ((h : G) * (g⁻¹)⁻¹) = _
  rw [inv_inv, mul_assoc]

variable [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]

/-- The pullback of a bi-invariant measure to a measurable normal subgroup is invariant
under ambient conjugation. -/
theorem measurePreserving_normalSubgroupConjugation
    (H : Subgroup G) [H.Normal] (hH : MeasurableSet (H : Set G))
    (μ : Measure G) [IsMulLeftInvariant μ] [IsMulRightInvariant μ] (g : G) :
    MeasurePreserving (normalSubgroupConjugation H g)
      (μ.comap Subtype.val) (μ.comap Subtype.val) := by
  let a := normalSubgroupConjugation H g
  let b (x : G) := g * x * g⁻¹
  let ν : Measure H := μ.comap (Subtype.val : H → G)
  have hb : MeasurePreserving b μ μ :=
    (measurePreserving_mul_right μ g⁻¹).comp (measurePreserving_mul_left μ g)
  have hbH : b ⁻¹' (H : Set G) = H := by
    ext x
    change g * x * g⁻¹ ∈ H ↔ x ∈ H
    exact ⟨fun hx => by
      have h := (inferInstance : H.Normal).conj_mem _ hx g⁻¹
      simpa only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using h,
      fun hx => (inferInstance : H.Normal).conj_mem _ hx g⟩
  have hres : MeasurePreserving b (μ.restrict (H : Set G)) (μ.restrict (H : Set G)) := by
    simpa only [hbH] using hb.restrict_preimage hH
  have hval : MeasurableEmbedding (Subtype.val : H → G) :=
    MeasurableEmbedding.subtype_coe hH
  have hmap : ν.map (Subtype.val : H → G) = μ.restrict (H : Set G) :=
    map_comap_subtype_coe hH μ
  refine ⟨a.continuous.measurable, hval.map_injective ?_⟩
  calc
    (ν.map a).map (Subtype.val : H → G) = ν.map (b ∘ (Subtype.val : H → G)) :=
      Measure.map_map hval.measurable a.continuous.measurable
    _ = (ν.map (Subtype.val : H → G)).map b :=
      (Measure.map_map hb.measurable hval.measurable).symm
    _ = ν.map (Subtype.val : H → G) := by rw [hmap, hres.map_eq]

/-- The sum of the translates of a subgroup character by the inverse coset representatives. -/
def normalSubgroupCharacterSum (H : Subgroup G) [H.Normal]
    (r : G ⧸ H → G) (Θ : H → ℂ) (h : H) : ℂ :=
  ∑ᶠ q, Θ ((normalSubgroupConjugation H (r q)).symm h)

variable {V E : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Integrating the conjugate character sum against a subgroup-supported test gives
the sum of the traces of the ambient operator compressed along a retraction. -/
theorem integral_normalSubgroupCharacterSum_eq_traceSum
    (H : Subgroup G) [H.Normal] [Finite (G ⧸ H)] (hH : MeasurableSet (H : Set G))
    (μ : Measure G) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
    (ρ : G →* (V →L[ℂ] V)) (σ : H →* (E →L[ℂ] E))
    (i : E →L[ℂ] V) (p : V →L[ℂ] E) (hpi : ∀ x : E, p (i x) = x)
    (hi : ∀ (h : H) (x : E), ρ (h : G) (i x) = i (σ h x))
    (Θ : H → ℂ) (r : G ⧸ H → G)
    (f : G → ℂ) (hf : ∀ g ∉ H, f g = 0) (T : V →L[ℂ] V)
    (hT : ∀ v : V, Integrable (fun g : G => f g • ρ g v) μ ∧
      T v = ∫ g : G, f g • ρ g v ∂μ)
    (htrace : ∀ q, Integrable (fun h : H => f (r q * (h : G) * (r q)⁻¹) * Θ h)
        (μ.comap Subtype.val) ∧
      ∃ U : E →L[ℂ] E,
        operatorTrace U = (∫ h : H, f (r q * (h : G) * (r q)⁻¹) * Θ h
          ∂(μ.comap Subtype.val)) ∧
        ∀ x : E, U x = ∫ h : H, f (r q * (h : G) * (r q)⁻¹) • σ h x
          ∂(μ.comap Subtype.val)) :
    (∫ h : H, f h * normalSubgroupCharacterSum H r Θ h ∂(μ.comap Subtype.val)) =
      conjugateCompressionTraceSum ρ i p H r T := by
  classical
  let ν : Measure H := μ.comap Subtype.val
  let a (q : G ⧸ H) := normalSubgroupConjugation H (r q)
  let F (q : G ⧸ H) (h : H) := f h * Θ ((a q).symm h)
  have hpres (q : G ⧸ H) : MeasurePreserving (a q) ν ν :=
    measurePreserving_normalSubgroupConjugation H hH μ (r q)
  have hme (q : G ⧸ H) : MeasurableEmbedding (a q) :=
    (a q).isOpenEmbedding.measurableEmbedding
  have hcomp (q : G ⧸ H) (h : H) :
      F q (a q h) = f (r q * (h : G) * (r q)⁻¹) * Θ h := by
    simp only [F, Homeomorph.symm_apply_apply, a, normalSubgroupConjugation_coe]
  have hInt (q : G ⧸ H) : Integrable (F q) ν :=
    ((hpres q).integrable_comp_emb (hme q)).mp
      ((htrace q).1.congr (ae_of_all _ fun h => (hcomp q h).symm))
  have hEq (q : G ⧸ H) :
      (∫ h : H, F q h ∂ν) = operatorTrace (conjugateCompressionAlong ρ i p T (r q)) := by
    obtain ⟨U, htr, hU⟩ := (htrace q).2
    have hcompU : conjugateCompressionAlong ρ i p T (r q) = U := by
      apply ContinuousLinearMap.ext
      intro x
      exact (conjugateCompressionAlong_integral ρ i p H hH μ σ hpi hi f hf T hT (r q) x).2.trans
        (hU x).symm
    rw [hcompU, htr, ← (hpres q).integral_comp (hme q) (F q)]
    exact integral_congr_ae (ae_of_all _ (hcomp q))
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  simp only [normalSubgroupCharacterSum, conjugateCompressionTraceSum,
    finsum_eq_sum_of_fintype, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ (fun q _ => hInt q)]
  exact Finset.sum_congr rfl fun q _ => hEq q

/-- For a test supported in the normal subgroup, integrating the sum of the conjugates
of a constituent character gives a fixed positive-real-part multiple of the ambient
trace. The scalar is uniform in the coset representatives and the test. -/
theorem exists_integral_sum_conjugates_eq_smul_trace
    (H : Subgroup G) [H.Normal] [Finite (G ⧸ H)] (hH : MeasurableSet (H : Set G))
    (μ : Measure G) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
    (ρ : G →* (V →L[ℂ] V))
    (hρ : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hirr : Langlands.Archimedean.IsTopologicallyIrreducible ρ)
    (C : Submodule ℂ V) [CompleteSpace C]
    (hC : ∀ g ∈ H, ∀ v ∈ C, ρ g v ∈ C) (hne : C ≠ ⊥)
    (σ : H →* (C →L[ℂ] C))
    (hσ : ∀ (h : H) (x : C), ρ (h : G) (x : V) = (σ h x : V))
    (Θ : H → ℂ) :
    ∃ c : ℂ, 1 ≤ c.re ∧
      ∀ (r : G ⧸ H → G), (∀ q, QuotientGroup.mk (r q) = q) →
        ∀ (f : G → ℂ), (∀ g ∉ H, f g = 0) →
          ∀ (T : V →L[ℂ] V), IsTraceClass T →
          (∀ v : V, Integrable (fun g : G => f g • ρ g v) μ ∧
            T v = ∫ g : G, f g • ρ g v ∂μ) →
          (∀ q, Integrable (fun h : H => f (r q * (h : G) * (r q)⁻¹) * Θ h)
              (μ.comap Subtype.val) ∧
            ∃ U : C →L[ℂ] C,
              operatorTrace U = (∫ h : H, f (r q * (h : G) * (r q)⁻¹) * Θ h
                ∂(μ.comap Subtype.val)) ∧
              ∀ x : C, U x = ∫ h : H, f (r q * (h : G) * (r q)⁻¹) • σ h x
                ∂(μ.comap Subtype.val)) →
          (∫ h : H, f h * (∑ᶠ q, Θ ((normalSubgroupConjugation H (r q)).symm h))
            ∂(μ.comap Subtype.val)) = c * operatorTrace T := by
  classical
  obtain ⟨c, hc, hsum⟩ :=
    Langlands.Archimedean.exists_sum_conjugateCompression_trace_eq_smul ρ C hρ hirr H hC hne
  refine ⟨c, hc, fun r hr f hf T hTtr hT htrace => ?_⟩
  refine (integral_normalSubgroupCharacterSum_eq_traceSum H hH μ ρ σ
    C.subtypeL C.orthogonalProjectionOnto C.orthogonalProjectionOnto_mem_subspace_eq_self
    hσ Θ r f hf T hT htrace).trans ?_
  exact hsum r hr T hTtr

end Langlands.RealReductive
