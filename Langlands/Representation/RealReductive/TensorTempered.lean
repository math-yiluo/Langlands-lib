import Langlands.Representation.RealReductive.TensorRealization
import Langlands.Representation.RealReductive.Tempered
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Coefficients of tensor factors

The first part proves an integrability statement on groups. Let `p : Z → X` be a continuous
homomorphism of topological groups with a continuous homomorphic section `s`, `μ` a Haar
measure on `Z`, and `g` a continuous function on `Z` with `g (s x * z) = g z` and `g 1 ≠ 0`.
For a compact neighbourhood `C` of `1` and `0 < c < ‖g 1‖`, the set
`S = {z | c < ‖g z‖, s(p z)⁻¹ z ∈ interior C}` is open and invariant under left translation
by `s(X)`, and `A ↦ μ (p⁻¹ A ∩ S)` is a Haar measure on `X` (`isHaarMeasure_sliceMeasure`).
Since `‖g‖ > c` on `S`, every continuous `f` with `z ↦ f (p z) * g z` in `L^q(μ)` lies in
`L^q` of this measure, and hence of every Haar measure on `X` when `X` is locally compact and
second countable (`memLp_of_memLp_mul`).

The second part applies this to a `TensorRealization π τ`: coefficients of pure tensors are
products of coefficients (`inner_map_action`), pure tensors of `K_i`-finite vectors are
`K`-finite (`map_mem_kFiniteVectors`), unitarity passes to the factors
(`inner_action_factor`, `isUnitary_factor`), and `L^q` coefficients on a group mapping to the
product pass to coefficients of a factor (`memLp_coefficient_factor`).
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology
open scoped ENNReal NNReal

namespace Langlands.RealReductive.TensorTempered

section Section

variable {Z X : Type*} [Group Z] [TopologicalSpace Z] [Group X] [TopologicalSpace X]

/-- The set of the construction: `c < ‖g z‖` and `s(p z)⁻¹ z` in the interior of `C`. -/
def weightSet (p : Z →* X) (s : X →* Z) (g : Z → ℂ) (c : ℝ) (C : Set Z) : Set Z :=
  {z | c < ‖g z‖} ∩ (fun z => (s (p z))⁻¹ * z) ⁻¹' interior C

/-- The measure `A ↦ μ (p⁻¹ A ∩ S)` on `X`. -/
def sliceMeasure [MeasurableSpace Z] [MeasurableSpace X] (p : Z →* X) (μ : Measure Z)
    (S : Set Z) : Measure X :=
  (μ.restrict S).map p

variable {p : Z →* X} (hp : Continuous p) {s : X →* Z} (hs : Continuous s)
  (hps : ∀ x, p (s x) = x) {g : Z → ℂ} (hg : Continuous g) (hgs : ∀ x z, g (s x * z) = g z)
  {c : ℝ} {C : Set Z}

include hp hs hg in
theorem isOpen_weightSet [IsTopologicalGroup Z] : IsOpen (weightSet p s g c C) :=
  (isOpen_lt continuous_const (continuous_norm.comp hg)).inter
    (isOpen_interior.preimage ((hs.comp hp).inv.mul continuous_id))

include hp in
theorem sliceMeasure_apply [MeasurableSpace Z] [OpensMeasurableSpace Z] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure Z) (S : Set Z) {A : Set X} (hA : MeasurableSet A) :
    sliceMeasure p μ S A = μ (p ⁻¹' A ∩ S) := by
  rw [sliceMeasure, Measure.map_apply hp.measurable hA,
    Measure.restrict_apply (hp.measurable hA)]

omit [TopologicalSpace X] in
include hps hgs in
theorem weightSet_mul (x : X) (z : Z) :
    s x * z ∈ weightSet p s g c C ↔ z ∈ weightSet p s g c C := by
  have hr : (s (p (s x * z)))⁻¹ * (s x * z) = (s (p z))⁻¹ * z := by
    rw [map_mul, hps, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  simp only [weightSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, hgs, hr]

omit [TopologicalSpace X] in
/-- The point `1` lies in the set of the construction when `c < ‖g 1‖` and `C` is a
neighbourhood of `1`. -/
theorem one_mem_weightSet (hc : c < ‖g 1‖) (hC : C ∈ 𝓝 (1 : Z)) :
    (1 : Z) ∈ weightSet p s g c C := by
  refine ⟨hc, ?_⟩
  simp only [Set.mem_preimage, map_one, inv_one, mul_one]
  exact mem_interior_iff_mem_nhds.2 hC

variable [IsTopologicalGroup Z] [MeasurableSpace Z] [BorelSpace Z] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X]

include hp hps hgs in
theorem isMulLeftInvariant_sliceMeasure (μ : Measure Z) [μ.IsMulLeftInvariant] :
    (sliceMeasure p μ (weightSet p s g c C)).IsMulLeftInvariant := by
  refine ⟨fun x₀ => Measure.ext fun A hA => ?_⟩
  have hmul : Measurable (fun x : X => x₀ * x) := measurable_const_mul x₀
  rw [Measure.map_apply hmul hA, sliceMeasure_apply hp _ _ (hmul hA), sliceMeasure_apply hp _ _ hA]
  have hset : p ⁻¹' ((fun x : X => x₀ * x) ⁻¹' A) ∩ weightSet p s g c C =
      (fun z : Z => s x₀ * z) ⁻¹' (p ⁻¹' A ∩ weightSet p s g c C) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, map_mul, hps,
      weightSet_mul hps hgs]
  rw [hset, measure_preimage_mul]

omit [IsTopologicalGroup X] in
include hp hs in
theorem sliceMeasure_lt_top [T2Space X] (μ : Measure Z) [IsFiniteMeasureOnCompacts μ] (hC : IsCompact C)
    {K : Set X} (hK : IsCompact K) : sliceMeasure p μ (weightSet p s g c C) K < ⊤ := by
  rw [sliceMeasure_apply hp _ _ hK.isClosed.measurableSet]
  have hsub : p ⁻¹' K ∩ weightSet p s g c C ⊆ (fun q : X × Z => s q.1 * q.2) '' (K ×ˢ C) := by
    intro z hz
    refine ⟨(p z, (s (p z))⁻¹ * z), ⟨hz.1, interior_subset hz.2.2⟩, ?_⟩
    simp only [mul_inv_cancel_left]
  exact (measure_mono hsub).trans_lt
    ((hK.prod hC).image ((hs.comp continuous_fst).mul continuous_snd)).measure_lt_top

omit [IsTopologicalGroup X] in
include hp hs hps hg hgs in
theorem sliceMeasure_open_pos (μ : Measure Z) [μ.IsOpenPosMeasure] (hc : c < ‖g 1‖)
    (hC : C ∈ 𝓝 (1 : Z)) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    sliceMeasure p μ (weightSet p s g c C) U ≠ 0 := by
  rw [sliceMeasure_apply hp _ _ hU.measurableSet]
  obtain ⟨x, hx⟩ := hne
  refine ((hU.preimage hp).inter (isOpen_weightSet hp hs hg)).measure_ne_zero μ
    ⟨s x, ?_, ?_⟩
  · simpa only [Set.mem_preimage, hps] using hx
  · simpa only [mul_one] using (weightSet_mul hps hgs x 1).2 (one_mem_weightSet hc hC)

include hp hs hps hg hgs in
/-- The measure `A ↦ μ (p⁻¹ A ∩ S)` is a Haar measure on `X`. -/
theorem isHaarMeasure_sliceMeasure [T2Space X] (μ : Measure Z) [μ.IsHaarMeasure] (hc : c < ‖g 1‖)
    (hC : IsCompact C) (hC₁ : C ∈ 𝓝 (1 : Z)) :
    (sliceMeasure p μ (weightSet p s g c C)).IsHaarMeasure where
  toIsFiniteMeasureOnCompacts := ⟨fun _ hK => sliceMeasure_lt_top hp hs μ hC hK⟩
  toIsMulLeftInvariant := isMulLeftInvariant_sliceMeasure hp hps hgs μ
  toIsOpenPosMeasure := ⟨fun _ hU hne => sliceMeasure_open_pos hp hs hps hg hgs μ hc hC₁ hU hne⟩

omit [IsTopologicalGroup X] in
include hp hs hg in
/-- `L^q` bound on the slice: if `z ↦ f (p z) * g z` lies in `L^q(μ)`, then `f` lies in
`L^q` of the slice measure, since `‖g‖ > c > 0` on the set of the construction. -/
theorem memLp_sliceMeasure (μ : Measure Z) (hc : 0 < c) {f : X → ℂ} (hf : Continuous f)
    {q : ℝ≥0∞} (hfg : MemLp (fun z => f (p z) * g z) q μ) :
    MemLp f q (sliceMeasure p μ (weightSet p s g c C)) := by
  have hS : MeasurableSet (weightSet p s g c C) := (isOpen_weightSet hp hs hg).measurableSet
  rw [sliceMeasure, memLp_map_measure_iff hf.aestronglyMeasurable hp.aemeasurable]
  refine MemLp.of_le_mul (c := c⁻¹) (hfg.restrict _) (hf.comp hp).aestronglyMeasurable ?_
  refine (ae_restrict_mem hS).mono fun z hz => ?_
  rw [Function.comp_apply, norm_mul, le_inv_mul_iff₀ hc, mul_comm (‖f (p z)‖)]
  exact mul_le_mul_of_nonneg_right hz.1.le (norm_nonneg _)

include hp hs hps hg hgs in
/-- **Slice integrability.** Let `p : Z → X` be a continuous homomorphism with a continuous
homomorphic section `s`, and let `g` be a continuous function on `Z`, invariant under left
translation by `s(X)`, with `g 1 ≠ 0`. If `z ↦ f (p z) * g z` lies in `L^q` of a Haar measure
on `Z`, then `f` lies in `L^q` of some Haar measure on `X`. -/
theorem exists_isHaarMeasure_memLp [LocallyCompactSpace Z] [T2Space X] (μ : Measure Z) [μ.IsHaarMeasure] (hg₁ : g 1 ≠ 0)
    {f : X → ℂ} (hf : Continuous f) {q : ℝ≥0∞} (hfg : MemLp (fun z => f (p z) * g z) q μ) :
    ∃ ν : Measure X, ν.IsHaarMeasure ∧ MemLp f q ν := by
  obtain ⟨C, hC, hC₁⟩ := exists_compact_mem_nhds (1 : Z)
  have hpos : 0 < ‖g 1‖ := norm_pos_iff.2 hg₁
  refine ⟨sliceMeasure p μ (weightSet p s g (‖g 1‖ / 2) C),
    isHaarMeasure_sliceMeasure hp hs hps hg hgs μ (half_lt_self hpos) hC hC₁,
    memLp_sliceMeasure hp hs hg μ (half_pos hpos) hf hfg⟩

include hp hs hps hg hgs in
/-- **Slice integrability for every Haar measure.** Under the hypotheses of
`exists_isHaarMeasure_memLp`, and when `X` is locally compact and second countable, `f` lies in
`L^q` of every Haar measure on `X`, by uniqueness of Haar measure on `X`. -/
theorem memLp_of_memLp_mul [LocallyCompactSpace Z] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X]
    (μ : Measure Z) [μ.IsHaarMeasure] (ν : Measure X) [ν.IsHaarMeasure] (hg₁ : g 1 ≠ 0)
    {f : X → ℂ} (hf : Continuous f) {q : ℝ≥0∞} (hfg : MemLp (fun z => f (p z) * g z) q μ) :
    MemLp f q ν := by
  obtain ⟨ν₀, hν₀, hf₀⟩ := exists_isHaarMeasure_memLp hp hs hps hg hgs μ hg₁ hf hfg
  rw [Measure.isMulLeftInvariant_eq_smul ν ν₀]
  exact hf₀.smul_measure ENNReal.coe_ne_top

end Section

end Langlands.RealReductive.TensorTempered

namespace Langlands.RealReductive.HilbertRepresentation.TensorRealization

open scoped InnerProductSpace

universe u v w x

variable {ι : Type x} [Fintype ι] {G : ι → Type u} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] {π : HilbertRepresentation.{max u x, w} (∀ i, G i)}
  {τ : ∀ i, HilbertRepresentation.{u, v} (G i)} (R : TensorRealization π τ)

/-- Coefficients of pure tensors are products of coefficients of the factors. -/
theorem inner_map_action (y z : ∀ i, (τ i).Space) (g : ∀ i, G i) :
    ⟪R.map y, π.action g (R.map z)⟫_ℂ = ∏ i, ⟪y i, (τ i).action (g i) (z i)⟫_ℂ := by
  rw [R.map_action, R.inner_map]

/-- Pure tensors of `K_i`-finite vectors are `K`-finite, for a subgroup `K` of the product
whose elements have their `i`-th components in `K_i`: the `K`-orbit of `Φ(y)` lies in the
image under `Φ` of the product of the finite-dimensional spans of the `K_i`-orbits of the
`y i`, which spans a finite-dimensional space. -/
theorem map_mem_kFiniteVectors (K : Subgroup (∀ i, G i)) (Kf : ∀ i, Subgroup (G i))
    (hK : ∀ k ∈ K, ∀ i, k i ∈ Kf i) {y : ∀ i, (τ i).Space}
    (hy : ∀ i, y i ∈ Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation (τ i).action) (Kf i)) :
    R.map y ∈ Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation π.action) K := by
  rw [Langlands.Archimedean.mem_kFiniteVectors_iff]
  let V : ∀ i, Submodule ℂ (τ i).Space := fun i =>
    Submodule.span ℂ (Set.range fun k : Kf i =>
      Langlands.Archimedean.linearRepresentation (τ i).action (k : G i) (y i))
  have : ∀ i, FiniteDimensional ℂ (V i) := fun i =>
    (Langlands.Archimedean.mem_kFiniteVectors_iff _ _ _).1 (hy i)
  let f : MultilinearMap ℂ (fun i => V i) π.Space :=
    R.map.toMultilinearMap.compLinearMap fun i => (V i).subtype
  have hle : Submodule.span ℂ (Set.range fun k : K =>
      Langlands.Archimedean.linearRepresentation π.action (k : ∀ i, G i) (R.map y)) ≤
      LinearMap.range (PiTensorProduct.lift f) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨PiTensorProduct.tprod ℂ (fun i => (⟨_,
      Submodule.subset_span ⟨⟨(k : ∀ i, G i) i, hK k k.2 i⟩, rfl⟩⟩ : V i)), ?_⟩
    rw [PiTensorProduct.lift.tprod]
    change R.map (fun i => (τ i).action ((k : ∀ i, G i) i) (y i)) =
      π.action (k : ∀ i, G i) (R.map y)
    rw [R.map_action]
  exact Submodule.finiteDimensional_of_le hle

variable [DecidableEq ι]

include R in
/-- **Unitarity passes to the factors pointwise.** If `π(1, …, h, …, 1)` preserves inner
products and `π` is nonzero, then `τ_i(h)` preserves inner products: on the slice through
nonzero vectors `y j`, inner products are multiplied by the nonzero constant
`∏_{j ≠ i} ⟪y j, y j⟫`. -/
theorem inner_action_factor [Nontrivial π.Space] (i : ι) (h : G i)
    (hπ : ∀ a b : π.Space,
      ⟪π.action (Pi.mulSingle i h) a, π.action (Pi.mulSingle i h) b⟫_ℂ = ⟪a, b⟫_ℂ)
    (z z' : (τ i).Space) :
    ⟪(τ i).action h z, (τ i).action h z'⟫_ℂ = ⟪z, z'⟫_ℂ := by
  have hfac (j : ι) : ∃ w : (τ j).Space, w ≠ 0 := by
    have := R.nontrivial_factor j
    exact exists_ne 0
  choose y hy using hfac
  have hc : ∏ j ∈ Finset.univ.erase i, ⟪y j, y j⟫_ℂ ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => inner_self_ne_zero.2 (hy j)
  have h' := hπ (R.slice y i z) (R.slice y i z')
  rw [R.slice_action, R.slice_action, R.inner_slice, R.inner_slice] at h'
  exact mul_left_cancel₀ hc h'

include R in
/-- The factors of a nonzero unitary tensor product are unitary. -/
theorem isUnitary_factor [Nontrivial π.Space] (hπ : π.IsUnitary) (i : ι) : (τ i).IsUnitary :=
  fun h z z' => R.inner_action_factor i h (hπ _) z z'

/-- **`L^q` coefficients pass to a factor.** Let `φ : Z → ∏ j, G j` be a continuous
homomorphism from a locally compact group, `p : Z → X` a continuous homomorphism with a
continuous homomorphic section `s`, and `ψ : X → G i` a homomorphism with `φ(z)_i = ψ(p z)`
and `φ(s x)_j = 1` for `j ≠ i`. Fix vectors `y j ≠ 0` for `j ≠ i`. If the coefficient
`z ↦ ⟪Φ(y; v), π(φ z) Φ(y; w)⟫` of the pure tensors with `v`, `w` in the slot `i` lies in
`L^q` of a Haar measure on `Z`, then `x ↦ ⟪v, τ_i(ψ x) w⟫` lies in `L^q` of every Haar measure
on `X`. -/
theorem memLp_coefficient_factor {Z X : Type*} [Group Z] [TopologicalSpace Z]
    [IsTopologicalGroup Z] [LocallyCompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (i : ι) {φ : Z →* ∀ j, G j} (hφ : Continuous φ) {p : Z →* X} (hp : Continuous p)
    {s : X →* Z} (hs : Continuous s) (hps : ∀ x, p (s x) = x) (ψ : X →* G i)
    (hψ : ∀ z, φ z i = ψ (p z)) (hφs : ∀ x j, j ≠ i → φ (s x) j = 1)
    {y : ∀ j, (τ j).Space} (hy : ∀ j, j ≠ i → y j ≠ 0) (v w : (τ i).Space)
    (μ : Measure Z) [μ.IsHaarMeasure] (ν : Measure X) [ν.IsHaarMeasure] {q : ℝ≥0∞}
    (h : MemLp (fun z => ⟪R.map (Function.update y i v),
      π.action (φ z) (R.map (Function.update y i w))⟫_ℂ) q μ) :
    MemLp (fun x => ⟪v, (τ i).action (ψ x) w⟫_ℂ) q ν := by
  set g : Z → ℂ := fun z => ∏ j ∈ Finset.univ.erase i, ⟪y j, (τ j).action (φ z j) (y j)⟫_ℂ
    with hg_def
  have hcoef (j : ι) : Continuous fun z : Z => ⟪y j, (τ j).action (φ z j) (y j)⟫_ℂ :=
    continuous_const.inner ((τ j).continuous_action.comp
      (((continuous_apply j).comp hφ).prodMk continuous_const))
  have hg : Continuous g := continuous_finsetProd _ fun j _ => hcoef j
  have hgs : ∀ x z, g (s x * z) = g z := by
    intro x z
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [map_mul, Pi.mul_apply, hφs x j (Finset.ne_of_mem_erase hj), one_mul]
  have hg₁ : g 1 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
    rw [map_one, Pi.one_apply, map_one, one_apply_eq_self]
    exact inner_self_ne_zero.2 (hy j (Finset.ne_of_mem_erase hj))
  have hψc : Continuous ψ := by
    have : (ψ : X → G i) = fun x => φ (s x) i := funext fun x => by rw [hψ, hps]
    rw [this]
    exact (continuous_apply i).comp (hφ.comp hs)
  have hf : Continuous fun x : X => ⟪v, (τ i).action (ψ x) w⟫_ℂ :=
    continuous_const.inner ((τ i).continuous_action.comp (hψc.prodMk continuous_const))
  have heq : ∀ z, ⟪R.map (Function.update y i v),
      π.action (φ z) (R.map (Function.update y i w))⟫_ℂ =
        ⟪v, (τ i).action (ψ (p z)) w⟫_ℂ * g z := by
    intro z
    rw [R.inner_map_action, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · rw [Function.update_self, Function.update_self, hψ]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hji := Finset.ne_of_mem_erase hj
      rw [Function.update_of_ne hji, Function.update_of_ne hji]
  exact TensorTempered.memLp_of_memLp_mul hp hs hps hg hgs μ ν hg₁ hf
    (by simpa only [heq] using h)

end Langlands.RealReductive.HilbertRepresentation.TensorRealization
