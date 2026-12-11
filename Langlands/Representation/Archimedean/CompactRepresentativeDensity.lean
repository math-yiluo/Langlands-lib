import Langlands.Analysis.LocalConvolutionContinuity
import Langlands.Analysis.CompactTranslationDerivative
import Langlands.Representation.Archimedean.CompactUnitaryFiniteVectors
import Langlands.Representation.CompactRepresentativeWeights
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.UrysohnsLemma

/-!
# Density of representative functions on a compact group

The left regular representation on Haar `L²` supplies separating compact-finite
coefficients. The scalar finite-translation weights are therefore uniformly dense.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace Langlands.Archimedean

open CompactRepresentativeWeights Langlands.FiniteVectors

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [μ.IsHaarMeasure]

section LeftRegular

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "H" => Lp V 2 μ

/-- Left translation on the Haar `L²` space of a compact group. -/
noncomputable def compactLeftRegular : K →* (H →L[ℂ] H) where
  toFun k := (Lp.compMeasurePreservingₗᵢ ℂ (fun a => k⁻¹ * a)
    (measurePreserving_mul_left μ k⁻¹)).toContinuousLinearMap
  map_one' := by
    apply ContinuousLinearMap.ext
    intro v
    change Lp.compMeasurePreserving (fun a : K => (1 : K)⁻¹ * a) _ v = v
    simp only [inv_one, one_mul]
    exact Lp.compMeasurePreserving_id_apply v
  map_mul' k l := by
    apply ContinuousLinearMap.ext
    intro v
    change Lp.compMeasurePreserving (fun a => (k * l)⁻¹ * a) _ v =
      Lp.compMeasurePreserving (fun a => k⁻¹ * a) _
        (Lp.compMeasurePreserving (fun a => l⁻¹ * a) _ v)
    simpa only [Function.comp_def, mul_inv_rev, mul_assoc] using
      Lp.compMeasurePreserving_comp_apply v (measurePreserving_mul_left μ l⁻¹)
        (measurePreserving_mul_left μ k⁻¹)

omit [T2Space K] [CompactSpace K] in
theorem norm_compactLeftRegular (k : K) (v : H) :
    ‖compactLeftRegular μ k v‖ = ‖v‖ :=
  Lp.norm_compMeasurePreserving v _

omit [T2Space K] [CompactSpace K] in
include μ in
theorem isContinuousRepresentation_compactLeftRegular
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] :
    IsContinuousRepresentation (compactLeftRegular (V := V) μ) := by
  change Continuous (fun p : K × H => compactLeftRegular μ p.1 p.2)
  let r : C(K × K, K) := ⟨fun p => p.1⁻¹ * p.2, continuous_fst.inv.mul continuous_snd⟩
  have hr (k : K) : MeasurePreserving (r.curry k) μ μ :=
    measurePreserving_mul_left μ k⁻¹
  exact continuous_snd.compMeasurePreservingLp (r.curry.continuous.comp continuous_fst)
    (fun p : K × H => hr p.1) ENNReal.ofNat_ne_top

variable [SecondCountableTopologyEither K V]

omit [T2Space K] in
/-- Passage from continuous to square-integrable functions intertwines inverse
left translations. -/
theorem compactLeftRegular_toLp (k : K) (f : C(K, V)) :
    compactLeftRegular μ k (ContinuousMap.toLp 2 μ ℂ f) =
      ContinuousMap.toLp 2 μ ℂ (Langlands.Analysis.compactLeftTranslate k⁻¹ f) := by
  apply Lp.ext
  have hk := measurePreserving_mul_left μ k⁻¹
  refine (Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 μ ℂ f) hk).trans ?_
  exact (hk.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp μ f)).trans
    (ContinuousMap.coeFn_toLp μ (Langlands.Analysis.compactLeftTranslate k⁻¹ f)).symm

end LeftRegular

local notation "H" => Lp ℂ 2 μ

private theorem exists_compactLeftRegular_ne {x y : K} (hxy : x ≠ y) :
    ∃ u : H, compactLeftRegular (V := ℂ) μ x u ≠ compactLeftRegular (V := ℂ) μ y u := by
  have hi : x⁻¹ ≠ y⁻¹ := inv_injective.ne hxy
  obtain ⟨r, hr₀, hr₁, _⟩ := exists_continuous_zero_one_of_isClosed
    (s := {x⁻¹}) (t := {y⁻¹}) isClosed_singleton isClosed_singleton
    (Set.disjoint_left.mpr fun _ hx hy =>
      hi ((Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hy)))
  let f : C(K, ℂ) := ⟨fun k => (r k : ℂ), Complex.continuous_ofReal.comp r.continuous⟩
  refine ⟨ContinuousMap.toLp 2 μ ℂ f, ?_⟩
  rw [compactLeftRegular_toLp, compactLeftRegular_toLp]
  intro hLp
  have heq := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ hLp
  have h := congrArg (fun c : C(K, ℂ) => c 1) heq
  simp only [Langlands.Analysis.compactLeftTranslate_apply, mul_one] at h
  change (r x⁻¹ : ℂ) = (r y⁻¹ : ℂ) at h
  rw [hr₀ (Set.mem_singleton _), hr₁ (Set.mem_singleton _)] at h
  simp at h

private noncomputable def compactLeftRegularCoefficient [μ.InnerRegularCompactLTTop] (u : H) :
    Representation.IntertwiningMap
      (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (compactLeftRegular (V := ℂ) μ))
      leftRegular where
  toLinearMap :=
    { toFun := fun v => ⟨fun k => ⟪compactLeftRegular (V := ℂ) μ k u, v⟫_ℂ,
        ((isContinuousRepresentation_compactLeftRegular (V := ℂ) μ).comp
          (continuous_id.prodMk continuous_const)).inner continuous_const⟩
      map_add' v w := by
        ext k
        change ⟪compactLeftRegular (V := ℂ) μ k u, v + w⟫_ℂ =
          ⟪compactLeftRegular (V := ℂ) μ k u, v⟫_ℂ + ⟪compactLeftRegular (V := ℂ) μ k u, w⟫_ℂ
        exact inner_add_right _ _ _
      map_smul' c v := by
        ext k
        change ⟪compactLeftRegular (V := ℂ) μ k u, c • v⟫_ℂ =
          c * ⟪compactLeftRegular (V := ℂ) μ k u, v⟫_ℂ
        exact inner_smul_right _ _ _ }
  isIntertwining' k := by
    ext v a
    let L := compactLeftRegular (V := ℂ) μ
    change ⟪L a u, L k v⟫_ℂ = ⟪L (k⁻¹ * a) u, v⟫_ℂ
    have h : L k (L (k⁻¹ * a) u) = L a u := by
      change (L k * L (k⁻¹ * a)) u = _
      rw [← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [← h]
    exact (LinearMap.norm_map_iff_inner_map_map (L k)).mp
      (norm_compactLeftRegular (V := ℂ) μ k) _ _

include μ in
/-- Finite left-translation scalar functions are uniformly dense on a compact group
with regular left Haar measure. -/
theorem dense_finiteWeights_of_haar [μ.InnerRegularCompactLTTop] :
    Dense (finiteWeights (K := K) : Set C(K, ℂ)) := by
  have hsep : (finiteWeights (K := K)).toSubalgebra.SeparatesPoints := by
    intro x y hxy
    obtain ⟨u, hu⟩ := exists_compactLeftRegular_ne μ hxy
    let d := compactLeftRegular (V := ℂ) μ x u - compactLeftRegular (V := ℂ) μ y u
    let ℓ := innerSL ℂ d
    have hOpen : IsOpen {v : H | ℓ v ≠ 0} :=
      (isClosed_eq ℓ.continuous continuous_const).isOpen_compl
    have hNonempty : {v : H | ℓ v ≠ 0}.Nonempty := by
      refine ⟨d, ?_⟩
      change ⟪d, d⟫_ℂ ≠ 0
      simpa only [ne_eq, inner_self_eq_zero, d, sub_eq_zero] using hu
    have hd := dense_finiteVectors_of_compact_unitary (compactLeftRegular (V := ℂ) μ) μ
      (isContinuousRepresentation_compactLeftRegular (V := ℂ) μ) (norm_compactLeftRegular (V := ℂ) μ)
    obtain ⟨v, hv, hneq⟩ := hd.exists_mem_open hOpen hNonempty
    let c := compactLeftRegularCoefficient μ u v
    have hc : c ∈ finiteWeights := IsFiniteVector.map (compactLeftRegularCoefficient μ u) hv
    refine ⟨c, ⟨c, hc, rfl⟩, ?_⟩
    change ℓ v ≠ 0 at hneq
    change ⟪d, v⟫_ℂ ≠ 0 at hneq
    exact sub_ne_zero.mp (by simpa only [d, inner_sub_left] using hneq :
      ⟪compactLeftRegular (V := ℂ) μ x u, v⟫_ℂ - ⟪compactLeftRegular (V := ℂ) μ y u, v⟫_ℂ ≠ 0)
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (finiteWeights (K := K)) hsep
  rw [dense_iff_closure_eq]
  exact congrArg (fun A : StarSubalgebra ℂ C(K, ℂ) => (A : Set C(K, ℂ))) htop

end Langlands.Archimedean
