import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactLeviAveraging
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedCompactPairing

/-! # Separation of the compact integral pairing -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor
  Langlands.Global.ArchimedeanCompactBlocks

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}
  {π π' : Blocks F B} {s t : Fin B.length → ℂ}

private theorem kFiniteLeviProduct_le_leviProduct (π : Blocks F B) :
    kFiniteLeviProduct π ≤ leviProduct π :=
  Submodule.span_le.mpr (by
    rintro _ ⟨v, rfl⟩
    exact Submodule.subset_span ⟨fun i => ⟨(v i).val, (v i).2.1⟩, rfl⟩)

private def conjugateFlip
    (H : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ) :
    (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ where
  toFun w :=
    { toFun := fun v => star (H v w)
      map_add' := by intros; simp only [map_add, LinearMap.add_apply, star_add]
      map_smul' := by
        intros
        simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply,
          star_mul, star_star, RingHom.id_apply]
        exact mul_comm _ _ }
  map_add' := by intros; ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.add_apply, map_add, star_add]
  map_smul' := by
    intros
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
      smul_eq_mul, starRingEnd_apply, star_mul]
    exact mul_comm _ _

variable [MeasurableSpace (unitaryCompact F N)] [OpensMeasurableSpace (unitaryCompact F N)]
  (μ : Measure (unitaryCompact F N)) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
  [MeasurableSpace (∀ i, unitaryCompact F (B.size i))]
  [OpensMeasurableSpace (∀ i, unitaryCompact F (B.size i))]
  [MeasurableMul (∀ i, unitaryCompact F (B.size i))]
  (ν : Measure (∀ i, unitaryCompact F (B.size i)))
  [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure] [ν.IsMulRightInvariant]
  (κ : CompactFactor F N)
  (H : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ)
  (hInv : ∀ (r : ∀ i, unitaryCompact F (B.size i)) {a b},
    a ∈ kFiniteLeviProduct π → b ∈ kFiniteLeviProduct π' →
    H (fun m => a (m * compactLeviPoint B r)) (fun m => b (m * compactLeviPoint B r)) = H a b)

include ν κ hInv in
private theorem inducedCompactPairing_separatingLeft
    (hL : ∀ a : kFiniteLeviProduct π, (∀ b : kFiniteLeviProduct π', H a b = 0) → a = 0)
    (f : inducedKFinite π s) (h : ∀ g : inducedKFinite π' t, inducedCompactPairing μ H f g = 0) :
    f = 0 := by
  by_contra hf
  let a := compactRestriction f
  have ha (k : unitaryCompact F N) : a k ∈ kFiniteLeviProduct π :=
    slice_mem_kFiniteLeviProduct f k
  have hk : ∃ k, a k ≠ 0 := by
    by_contra! hzero
    apply hf
    apply compactRestriction_injective s
    simpa only [map_zero, Pi.zero_apply] using (funext hzero : a = 0)
  obtain ⟨k₀, hk₀⟩ := hk
  have hv : ∃ v, H (a k₀) (kFiniteProduct π' v) ≠ 0 := by
    by_contra! hzero
    have hker : kFiniteLeviProduct π' ≤ (H (a k₀)).ker :=
      Submodule.span_le.mpr (by
        rintro _ ⟨v, rfl⟩
        exact LinearMap.mem_ker.mpr (hzero v))
    have hzero' := hL ⟨a k₀, ha k₀⟩ fun b => LinearMap.mem_ker.mp (hker b.2)
    exact hk₀ (congrArg Subtype.val hzero')
  obtain ⟨v, hv⟩ := hv
  obtain ⟨A, hmem, hA, hCont⟩ := exists_compactLevi_average ν H v
  let w := inverseCompactLeviTranslate π' v
  have hw (q r : ∀ i, unitaryCompact F (B.size i)) :
      (fun m => w (q * r) (m * compactLeviPoint B r)) = w q := by
    funext m
    change kFiniteProduct π' v ((m * compactLeviPoint B r) * (compactLeviPoint B (q * r))⁻¹) = _
    rw [compactLeviPoint_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
    rfl
  let φ (k : unitaryCompact F N) := A (a k)
  have hcov (r : ∀ i, unitaryCompact F (B.size i)) (k : unitaryCompact F N)
      (m : B.Levi F) : φ (compactLeviEmbedding F B r * k) m = φ k (m * compactLeviPoint B r) := by
    let eval (m : B.Levi F) : (B.Levi F → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj m
    change eval m (A (a (compactLeviEmbedding F B r * k))) =
      eval (m * compactLeviPoint B r) (A (a k))
    rw [hA, hA]
    conv_rhs => rw [← integral_mul_right_eq_self (μ := ν) _ r]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    have har : (fun m => a k (m * compactLeviPoint B r)) =
        a (compactLeviEmbedding F B r * k) :=
      (funext (compactRestriction_compactLevi_mul f r k)).symm
    have hPair := hInv r (ha k) (inverseCompactLeviTranslate_mem π' v (q * r))
    change H (fun m => a k (m * compactLeviPoint B r))
      (fun m => w (q * r) (m * compactLeviPoint B r)) = H (a k) (w (q * r)) at hPair
    rw [har, hw] at hPair
    change star (H (a (compactLeviEmbedding F B r * k)) (w q)) * w q m =
      star (H (a k) (w (q * r))) * w (q * r) (m * compactLeviPoint B r)
    rw [hPair, congrFun (hw q r) m]
  obtain ⟨ι, _, x, e, _, hexp⟩ := exists_compact_slice_expansion f.2.2 ha
  obtain ⟨g, hg⟩ := exists_inducedKFinite_of_finite_chart (π' := π') (t := t) κ f.2.1.1 f.2.2
    x (fun i => A (e i)) (fun i => kFiniteLeviProduct_le_leviProduct π' (hmem (e i))) φ
    (fun k => by
      change A (slice B s f.val k) = _
      rw [hexp k, map_sum]
      simp only [map_smul]) hcov
  let (i : Fin B.length) : CompactSpace (unitaryCompact F (B.size i)) :=
    compactSpace_unitaryCompact_rclike (B.size i)
  let : CompactSpace (unitaryCompact F N) := compactSpace_unitaryCompact_rclike N
  let z k q := H (a k) (w q)
  have hz (k : unitaryCompact F N) : Continuous (z k) := hCont (H (a k))
  have hzI (k : unitaryCompact F N) : Integrable (fun q => star (z k q) * z k q) ν :=
    ((hz k).star.mul (hz k)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRe (k : unitaryCompact F N) :
      RCLike.re (H (a k) (compactRestriction g k)) = ∫ q, Complex.normSq (z k q) ∂ν := by
    rw [hg k]
    change RCLike.re (H (a k) (A (a k))) = _
    rw [hA, ← integral_re (hzI k)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    change (conj (z k q) * z k q).re = _
    rw [← Complex.normSq_eq_conj_mul_self]
    rfl
  have hz₀ : z k₀ 1 ≠ 0 := by
    have hpoint : compactLeviPoint B (1 : ∀ i, unitaryCompact F (B.size i)) = 1 := rfl
    have hw₁ : w 1 = kFiniteProduct π' v := by
      funext m
      change kFiniteProduct π' v (m * (compactLeviPoint B _)⁻¹) = _
      rw [hpoint, inv_one, mul_one]
    simpa only [z, hw₁] using hv
  have hpos : 0 < RCLike.re (H (a k₀) (compactRestriction g k₀)) := by
    rw [hRe]
    exact (Complex.continuous_normSq.comp (hz k₀)).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (μ := ν) (x := 1) (HasCompactSupport.of_compactSpace _)
      (fun q => Complex.normSq_nonneg _) (ne_of_gt (Complex.normSq_pos.mpr hz₀))
  have hOuter : 0 < ∫ k, RCLike.re (H (slice B s f.val k) (slice B t g.val k)) ∂μ :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := k₀)
      (RCLike.continuous_re.comp (continuous_slice_pairing H f g))
      (HasCompactSupport.of_compactSpace _)
      (fun k => by
        change 0 ≤ RCLike.re (H (a k) (compactRestriction g k))
        rw [hRe]
        exact integral_nonneg fun q => Complex.normSq_nonneg _) (ne_of_gt hpos)
  rw [integral_re (integrable_slice_pairing μ H f g)] at hOuter
  change 0 < RCLike.re (inducedCompactPairing μ H f g) at hOuter
  simp [h g] at hOuter

include ν κ hInv in
/-- If the invariant Levi pairing separates both sides, then its compact integral
separates the two induced modules. -/
theorem inducedCompactPairing_separating
    (hL : ∀ a : kFiniteLeviProduct π, (∀ b : kFiniteLeviProduct π', H a b = 0) → a = 0)
    (hR : ∀ b : kFiniteLeviProduct π', (∀ a : kFiniteLeviProduct π, H a b = 0) → b = 0) :
    (∀ f : inducedKFinite π s, (∀ g : inducedKFinite π' t, inducedCompactPairing μ H f g = 0) →
      f = 0) ∧
    (∀ g : inducedKFinite π' t, (∀ f : inducedKFinite π s, inducedCompactPairing μ H f g = 0) →
      g = 0) := by
  refine ⟨inducedCompactPairing_separatingLeft μ ν κ H hInv hL, ?_⟩
  intro g hg
  refine inducedCompactPairing_separatingLeft (π' := π) (t := s) μ ν κ (conjugateFlip H) ?_ ?_ g ?_
  · intro r b a hb ha
    change star (H _ _) = star (H a b)
    rw [hInv r ha hb]
  · intro b h
    apply hR b
    intro a
    have h' : star (H a b) = 0 := h a
    simpa only [star_star, star_zero] using congrArg star h'
  · intro f
    change (∫ k, conj (H (compactRestriction f k) (compactRestriction g k)) ∂μ) = 0
    rw [integral_conj, ← inducedCompactPairing_apply, hg f, map_zero]

end Langlands.NormalizedIntertwining.Archimedean
