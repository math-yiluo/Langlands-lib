import Mathlib.MeasureTheory.Integral.Bochner.Set
import Langlands.HarmonicAnalysis.SmoothWeakIntegral
import Langlands.Representation.Compact.ProjectionProof
import Langlands.Representation.Compact.OrbitMeanTranslation

/-!
# Weak integrals tested by arbitrary linear functionals under a compact symmetry

A weak integral `HasIntegral ρ μ x v` is tested only by the smooth functionals of `ρ`.
Suppose `ρ` is smooth, `x` is locally constant, and `μ` is finite on compact sets of a
Hausdorff integration space with measurable open sets. If a compact open subgroup `K`
fixes `v`, acts by measure-preserving maps, translates `x` covariantly, and preserves an
increasing compact open exhaustion, then every linear functional `Λ` with `Λ ∘ x`
integrable satisfies `∫ Λ (x a) dμ = Λ v`.
-/

noncomputable section

open MeasureTheory Filter Topology Set

namespace Langlands.HarmonicAnalysis.SmoothWeakIntegral

universe uX uG uV

section Exhaustion

variable {X : Type uX} [TopologicalSpace X]

/-- In a locally compact, Hausdorff, totally disconnected space every compact set lies in a
compact open set. -/
theorem exists_isCompact_isOpen_superset [T2Space X] [TotallyDisconnectedSpace X]
    [LocallyCompactSpace X] {K : Set X} (hK : IsCompact K) :
    ∃ U : Set X, IsCompact U ∧ IsOpen U ∧ K ⊆ U := by
  have key : ∀ x : X, ∃ V : Set X, IsCompact V ∧ IsOpen V ∧ x ∈ V := by
    intro x
    obtain ⟨s, hs, hsx⟩ := exists_compact_mem_nhds x
    obtain ⟨V, hVc, hVx, hVs⟩ :=
      exists_isClopen_mem_of_isOpen isOpen_interior (mem_interior_iff_mem_nhds.mpr hsx)
    exact ⟨V, hs.of_isClosed_subset hVc.isClosed (hVs.trans interior_subset), hVc.isOpen, hVx⟩
  choose V hVc hVo hVx using key
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover V (fun x _ => (hVo x).mem_nhds (hVx x))
  exact ⟨⋃ x ∈ t, V x, t.isCompact_biUnion (fun x _ => hVc x),
    isOpen_biUnion (fun x _ => hVo x), ht⟩

/-- A σ-compact, locally compact, Hausdorff, totally disconnected space is the increasing
union of a sequence of compact open sets. -/
theorem exists_compactOpen_exhaustion [T2Space X] [TotallyDisconnectedSpace X]
    [LocallyCompactSpace X] [SigmaCompactSpace X] :
    ∃ D : ℕ → Set X, Monotone D ∧ (∀ N, IsCompact (D N)) ∧ (∀ N, IsOpen (D N)) ∧
      ⋃ N, D N = univ := by
  choose U hUc hUo hKU using
    fun N : ℕ => exists_isCompact_isOpen_superset (isCompact_compactCovering X N)
  refine ⟨fun N => ⋃ i ∈ Finset.range (N + 1), U i, ?_, fun N => ?_, fun N => ?_, ?_⟩
  · intro N M hNM
    apply biUnion_subset_biUnion_left
    intro i hi
    simp only [Finset.coe_range, mem_Iio] at hi ⊢
    omega
  · exact (Finset.range (N + 1)).isCompact_biUnion (fun i _ => hUc i)
  · exact isOpen_biUnion (fun i _ => hUo i)
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨N, hN⟩ := mem_iUnion.1 ((iUnion_compactCovering X).symm ▸ mem_univ x :
      x ∈ ⋃ N, compactCovering X N)
    exact mem_iUnion.2 ⟨N, mem_biUnion (Finset.self_mem_range_succ N) (hKU N hN)⟩

variable {H : Type uG} [Group H] [TopologicalSpace H]

/-- If a compact subgroup `K` of a topological group acts continuously on `X`, an
exhaustion of `X` by compact open sets can be chosen with every set stable under `K`. -/
theorem exists_stable_compactOpen_exhaustion [T2Space X] [TotallyDisconnectedSpace X]
    [LocallyCompactSpace X] [SigmaCompactSpace X] (K : Subgroup H)
    (hK : IsCompact (K : Set H)) (act : H → X → X)
    (hcont : Continuous (fun q : H × X => act q.1 q.2))
    (act_one : ∀ a, act 1 a = a) (act_mul : ∀ k k' a, act (k * k') a = act k (act k' a)) :
    ∃ C : ℕ → Set X, Monotone C ∧ (∀ N, IsCompact (C N)) ∧ (∀ N, IsOpen (C N)) ∧
      (∀ k ∈ K, ∀ N, act k ⁻¹' C N = C N) ∧ ⋃ N, C N = univ := by
  obtain ⟨D, hDm, hDc, hDo, hDU⟩ := exists_compactOpen_exhaustion (X := X)
  have hcont_k (k : H) : Continuous (act k) :=
    hcont.comp (Continuous.prodMk_right k)
  have hinv (k : H) (a : X) : act k⁻¹ (act k a) = a := by
    rw [← act_mul, inv_mul_cancel, act_one]
  have himage (k : H) (S : Set X) : act k '' S = act k⁻¹ ⁻¹' S := by
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa only [mem_preimage, hinv] using ha
    · intro hb
      refine ⟨act k⁻¹ b, hb, ?_⟩
      rw [← act_mul, mul_inv_cancel, act_one]
  refine ⟨fun N => (fun q : H × X => act q.1 q.2) '' ((K : Set H) ×ˢ D N), ?_, fun N => ?_,
    fun N => ?_, ?_, ?_⟩
  · intro N M hNM
    exact image_mono (prod_mono subset_rfl (hDm hNM))
  · exact (hK.prod (hDc N)).image hcont
  · have hrep : (fun q : H × X => act q.1 q.2) '' ((K : Set H) ×ˢ D N) =
        ⋃ k ∈ (K : Set H), act k '' D N := by
      ext b
      simp only [mem_image, mem_prod, mem_iUnion, Prod.exists, exists_prop]
      constructor
      · rintro ⟨k, a, ⟨hk, ha⟩, rfl⟩
        exact ⟨k, hk, a, ha, rfl⟩
      · rintro ⟨k, hk, a, ha, rfl⟩
        exact ⟨k, a, ⟨hk, ha⟩, rfl⟩
    change IsOpen ((fun q : H × X => act q.1 q.2) '' ((K : Set H) ×ˢ D N))
    rw [hrep]
    refine isOpen_biUnion fun k _ => ?_
    rw [himage]
    exact (hDo N).preimage (hcont_k _)
  · intro k hk N
    ext a
    simp only [mem_preimage, mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨k', d, ⟨hk', hd⟩, he⟩
      refine ⟨k⁻¹ * k', d, ⟨K.mul_mem (K.inv_mem hk) hk', hd⟩, ?_⟩
      rw [act_mul, he, hinv]
    · rintro ⟨k', d, ⟨hk', hd⟩, rfl⟩
      exact ⟨k * k', d, ⟨K.mul_mem hk hk', hd⟩, act_mul _ _ _⟩
  · refine eq_univ_of_forall fun a => ?_
    obtain ⟨N, hN⟩ := mem_iUnion.1 (hDU.symm ▸ mem_univ a : a ∈ ⋃ N, D N)
    exact mem_iUnion.2 ⟨N, ⟨(1, a), ⟨K.one_mem, hN⟩, act_one a⟩⟩

end Exhaustion

section Symmetry

variable {X : Type uX} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [T2Space X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
variable {H : Type uG} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ H V}

/-- The truncation of a locally constant function to a compact open set, as a simple
function. -/
private def truncation (x : X → V) (hx : IsLocallyConstant x) (C : Set X) (hCc : IsCompact C)
    (hCo : IsOpen C) : SimpleFunc X V :=
  HarmonicAnalysis.compactlySupportedSimpleFunc (C.indicator x)
    (LocallyConstant.indicator ⟨x, hx⟩ ⟨hCc.isClosed, hCo⟩).isLocallyConstant
    (HasCompactSupport.intro hCc fun _a ha => indicator_of_notMem ha x)

omit [Module ℂ V] in
private theorem truncation_finMeasSupp (x : X → V) (hx : IsLocallyConstant x) (C : Set X)
    (hCc : IsCompact C) (hCo : IsOpen C) : (truncation x hx C hCc hCo).FinMeasSupp μ :=
  HarmonicAnalysis.compactlySupportedSimpleFunc_finMeasSupp μ _ _ _

/-- Every linear functional of the algebraic integral of a truncation is the set integral
of the functional of the integrand. -/
private theorem linear_integral_truncation (x : X → V) (hx : IsLocallyConstant x) (C : Set X)
    (hCc : IsCompact C) (hCo : IsOpen C) (L : V →ₗ[ℂ] ℂ) :
    L (AlgebraicIntegral.integral μ (truncation x hx C hCc hCo)) = ∫ a in C, L (x a) ∂μ := by
  have hf := truncation_finMeasSupp (μ := μ) x hx C hCc hCo
  rw [← AlgebraicIntegral.integral_linearMap _ hf L,
    AlgebraicIntegral.integral_eq_bochner _ (hf.map L.map_zero),
    ← MeasureTheory.integral_indicator hCo.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  change L (C.indicator x a) = C.indicator (fun a => L (x a)) a
  by_cases ha : a ∈ C
  · rw [indicator_of_mem ha, indicator_of_mem ha]
  · rw [indicator_of_notMem ha, indicator_of_notMem ha, map_zero]

omit [TopologicalSpace H] [IsTopologicalGroup H] in
/-- The algebraic integral of a truncation to a stable set is fixed by the symmetry. -/
private theorem truncation_integral_fixed (x : X → V) (hx : IsLocallyConstant x) (C : Set X)
    (hCc : IsCompact C) (hCo : IsOpen C) (k : H) (e : X → X) (he : MeasurePreserving e μ μ)
    (hcov : ∀ a, ρ k (x a) = x (e a)) (hC : e ⁻¹' C = C) :
    ρ k (AlgebraicIntegral.integral μ (truncation x hx C hCc hCo)) =
      AlgebraicIntegral.integral μ (truncation x hx C hCc hCo) := by
  have hf := truncation_finMeasSupp (μ := μ) x hx C hCc hCo
  have hcomp : (truncation x hx C hCc hCo).map (ρ k) =
      (truncation x hx C hCc hCo).comp e he.measurable := by
    ext a
    change ρ k (C.indicator x a) = C.indicator x (e a)
    have hmem : e a ∈ C ↔ a ∈ C := by
      rw [← mem_preimage, hC]
    by_cases ha : a ∈ C
    · rw [indicator_of_mem ha, indicator_of_mem (hmem.2 ha), hcov]
    · rw [indicator_of_notMem ha, indicator_of_notMem (fun h => ha (hmem.1 h)), map_zero]
  rw [← AlgebraicIntegral.integral_linearMap _ hf (ρ k), hcomp,
    AlgebraicIntegral.integral_comp_measurePreserving _ e he]

/-- Composition with the averaging projector of a compact open subgroup turns a linear
functional into a smooth one. -/
def averagedFunctional (hρ : IsSmooth ρ) (K : OpenSubgroup H) (hK : IsCompact (K : Set H))
    (Λ : V →ₗ[ℂ] ℂ) : SmoothDual ρ :=
  ⟨Λ.comp (Compact.averageMap ρ hρ K hK), K, by
    intro k
    apply LinearMap.ext
    intro w
    change Λ (Compact.averageMap ρ hρ K hK (ρ (k : H)⁻¹ w)) =
      Λ (Compact.averageMap ρ hρ K hK w)
    congr 1
    exact Compact.orbitMean_apply (ρ.comp K.toSubgroup.subtype) k⁻¹ w⟩

theorem averagedFunctional_apply (hρ : IsSmooth ρ) (K : OpenSubgroup H)
    (hK : IsCompact (K : Set H)) (Λ : V →ₗ[ℂ] ℂ) (w : V) :
    (averagedFunctional hρ K hK Λ).val w = Λ (Compact.averageMap ρ hρ K hK w) := rfl

/-- On vectors fixed by `K`, the averaged functional is the original functional. -/
theorem averagedFunctional_apply_of_mem (hρ : IsSmooth ρ) (K : OpenSubgroup H)
    (hK : IsCompact (K : Set H)) (Λ : V →ₗ[ℂ] ℂ) {w : V}
    (hw : w ∈ fixedVectors ρ K.toSubgroup) :
    (averagedFunctional hρ K hK Λ).val w = Λ w := by
  rw [averagedFunctional_apply, Compact.averageMap_id ρ hρ K hK w hw]

/-- **Arbitrary linear functionals of a weak integral under a compact symmetry.**
Let `ρ` be a smooth complex representation and let `x` be locally constant with weak
integral `v`. The measure is finite on compact sets of a Hausdorff space `X` with measurable
open sets. Suppose a compact open subgroup `K` fixes `v`, acts on `X` by measure-preserving
maps `act k` with `ρ k (x a) = x (act k a)`, and preserves an increasing exhaustion of `X`
by compact open sets. Then every linear functional `Λ` with `Λ ∘ x` integrable satisfies
`∫ Λ (x a) dμ = Λ v`. -/
theorem HasIntegral.linear_eq_integral (hρ : IsSmooth ρ) (K : OpenSubgroup H)
    (hK : IsCompact (K : Set H)) {x : X → V} {v : V} (hxv : HasIntegral ρ μ x v)
    (hv : v ∈ fixedVectors ρ K.toSubgroup) (hloc : IsLocallyConstant x) (act : H → X → X)
    (hpres : ∀ k ∈ K, MeasurePreserving (act k) μ μ)
    (hcov : ∀ k ∈ K, ∀ a, ρ k (x a) = x (act k a)) (C : ℕ → Set X) (hCm : Monotone C)
    (hCc : ∀ N, IsCompact (C N)) (hCo : ∀ N, IsOpen (C N))
    (hCs : ∀ k ∈ K, ∀ N, act k ⁻¹' C N = C N) (hCU : ⋃ N, C N = univ)
    (Λ : V →ₗ[ℂ] ℂ) (hΛ : MeasureTheory.Integrable (fun a => Λ (x a)) μ) :
    ∫ a, Λ (x a) ∂μ = Λ v := by
  let ℓ := averagedFunctional hρ K hK Λ
  obtain ⟨hℓi, hℓv⟩ := hxv ℓ
  -- the truncated algebraic integrals are fixed by `K`
  let w : ℕ → V := fun N =>
    AlgebraicIntegral.integral μ (truncation x hloc (C N) (hCc N) (hCo N))
  have hw (N : ℕ) : w N ∈ fixedVectors ρ K.toSubgroup := by
    intro k
    exact truncation_integral_fixed x hloc (C N) (hCc N) (hCo N) k (act k)
      (hpres k k.property) (hcov k k.property) (hCs k k.property N)
  -- the set integrals of `Λ ∘ x` and `ℓ ∘ x` agree on every truncation
  have hseq (N : ℕ) : ∫ a in C N, Λ (x a) ∂μ = ∫ a in C N, ℓ.val (x a) ∂μ := by
    rw [← linear_integral_truncation x hloc (C N) (hCc N) (hCo N) Λ,
      ← linear_integral_truncation x hloc (C N) (hCc N) (hCo N) ℓ.val]
    exact (averagedFunctional_apply_of_mem hρ K hK Λ (hw N)).symm
  have hmeas (N : ℕ) : MeasurableSet (C N) := (hCo N).measurableSet
  have h₁ := tendsto_setIntegral_of_monotone (μ := μ) (f := fun a => Λ (x a)) hmeas hCm
    (by rw [hCU]; exact hΛ.integrableOn)
  have h₂ := tendsto_setIntegral_of_monotone (μ := μ) (f := fun a => ℓ.val (x a)) hmeas hCm
    (by rw [hCU]; exact hℓi.integrableOn)
  rw [hCU, Measure.restrict_univ] at h₁ h₂
  have h₃ : ∫ a, Λ (x a) ∂μ = ∫ a, ℓ.val (x a) ∂μ :=
    tendsto_nhds_unique (h₁.congr hseq) h₂
  rw [h₃, hℓv]
  exact averagedFunctional_apply_of_mem hρ K hK Λ hv

end Symmetry

end Langlands.HarmonicAnalysis.SmoothWeakIntegral
