import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTensorForm
import Langlands.Representation.NormalizedIntertwining.Archimedean.SliceKFinite
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactRestriction
import Langlands.Representation.Archimedean.RealLeviProducts
import Langlands.Group.ClosedPolarCompact

/-!
# The compact pairing of block inductions

For a sesquilinear form `H` on functions on the block Levi, the pairing
`⟨f, g⟩ = ∫_K H(f(k), g(k)) dk` of `K`-finite vectors of `I(π, s)` through their slices. Its
integrand is continuous, and when `H` is Hermitian, positive semidefinite, and definite on the
tensor product of the `(𝔤, K)`-modules of the blocks, the pairing is positive definite. On a
finite-dimensional space of such vectors, point values of the slices are then bounded by the
pairing. See the paired Markdown.
-/

noncomputable section

open scoped ComplexConjugate Manifold ContDiff Matrix.Norms.Operator
open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ}

attribute [instance] compactSpace_unitaryCompact_rclike

variable {B : BlockShape N} {π : Blocks F B}

variable (B) in
/-- The slice at the identity, as a linear map on functions on `GL_N(F)`. -/
def sliceAtOne (s : Fin B.length → ℂ) :
    (Langlands.GeneralLinear N F → ℂ) →ₗ[ℂ] (B.Levi F → ℂ) where
  toFun f := slice B s f 1
  map_add' f g := by
    funext m
    simp [slice, mul_add]
  map_smul' c f := by
    funext m
    simp only [slice, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem slice_eq_sliceAtOne (s : Fin B.length → ℂ) (f : Langlands.GeneralLinear N F → ℂ)
    (k : Langlands.GeneralLinear N F) :
    slice B s f k = sliceAtOne B s (Whittaker.rightTranslation ℂ _ k f) := by
  funext m
  simp [sliceAtOne, slice, Whittaker.rightTranslation]

/-- The slices of a `K`-finite vector span a finite-dimensional space. -/
theorem finiteDimensional_span_slices {s : Fin B.length → ℂ} (f : inducedKFinite π s) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      slice B s (f : Langlands.GeneralLinear N F → ℂ) k)) := by
  have := (mem_kFiniteVectors_iff _ _ _).mp f.2.2
  have hle : Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      slice B s (f : Langlands.GeneralLinear N F → ℂ) k) ≤
      (Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : _)
          (f : Langlands.GeneralLinear N F → ℂ))).map (sliceAtOne B s) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe]
    dsimp only
    rw [slice_eq_sliceAtOne]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨k, rfl⟩)
  exact Submodule.finiteDimensional_of_le hle

/-- An interpolation formula for the slices of a `K`-finite vector. -/
theorem exists_slice_interp {s : Fin B.length → ℂ} (f : inducedKFinite π s) :
    ∃ (J : Type) (_ : Fintype J) (x : J → B.Levi F) (b : J → B.Levi F → ℂ),
      ∀ k : unitaryCompact F N, slice B s (f : Langlands.GeneralLinear N F → ℂ) k =
        ∑ j, slice B s (f : Langlands.GeneralLinear N F → ℂ) k (x j) • b j := by
  have := finiteDimensional_span_slices f
  obtain ⟨J, hJ, x, b, -, hb⟩ := RealLeviProducts.exists_interp
    (Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      slice B s (f : Langlands.GeneralLinear N F → ℂ) k))
  exact ⟨J, hJ, x, b, fun k => hb _ (Submodule.subset_span ⟨k, rfl⟩)⟩

theorem continuous_slice_apply {s : Fin B.length → ℂ} (f : inducedKFinite π s)
    (m : B.Levi F) :
    Continuous fun k : unitaryCompact F N =>
      slice B s (f : Langlands.GeneralLinear N F → ℂ) k m := by
  have hf : Continuous (f : Langlands.GeneralLinear N F → ℂ) := f.2.1.1.continuous
  exact continuous_const.mul (hf.comp (continuous_const.mul continuous_subtype_val))

/-- The integrand `k ↦ H(f(k), g(k))` of the compact pairing is continuous. -/
theorem continuous_pairing_integrand (H : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ)
    {s s' : Fin B.length → ℂ} (f : inducedKFinite π s) (g : inducedKFinite π s') :
    Continuous fun k : unitaryCompact F N =>
      H (slice B s (f : Langlands.GeneralLinear N F → ℂ) k)
        (slice B s' (g : Langlands.GeneralLinear N F → ℂ) k) := by
  obtain ⟨J, hJ, x, b, hb⟩ := exists_slice_interp f
  obtain ⟨J', hJ', x', b', hb'⟩ := exists_slice_interp g
  have hrep : ∀ k : unitaryCompact F N,
      H (slice B s (f : Langlands.GeneralLinear N F → ℂ) k)
        (slice B s' (g : Langlands.GeneralLinear N F → ℂ) k) =
      ∑ j', slice B s' (g : Langlands.GeneralLinear N F → ℂ) k (x' j') *
        ∑ j, conj (slice B s (f : Langlands.GeneralLinear N F → ℂ) k (x j)) * H (b j) (b' j') := by
    intro k
    conv_lhs => rw [hb k, hb' k]
    simp only [map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply]
  simp only [hrep]
  exact continuous_finsetSum _ fun j' _ => (continuous_slice_apply g (x' j')).mul
    (continuous_finsetSum _ fun j _ =>
      (Complex.continuous_conj.comp (continuous_slice_apply f (x j))).mul continuous_const)

variable [MeasurableSpace (unitaryCompact F N)] [BorelSpace (unitaryCompact F N)]

theorem integrable_pairing_integrand (H : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ)
    (μ : Measure (unitaryCompact F N)) [μ.IsHaarMeasure]
    {s s' : Fin B.length → ℂ} (f : inducedKFinite π s) (g : inducedKFinite π s') :
    Integrable (fun k : unitaryCompact F N =>
      H (slice B s (f : Langlands.GeneralLinear N F → ℂ) k)
        (slice B s' (g : Langlands.GeneralLinear N F → ℂ) k)) μ :=
  integrableOn_univ.mp
    ((continuous_pairing_integrand H f g).continuousOn.integrableOn_compact isCompact_univ)

/-- The compact pairing is positive on nonzero vectors. -/
theorem pairing_self_re_pos (H : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ)
    (hherm : ∀ φ ψ, conj (H ψ φ) = H φ ψ) (hnonneg : ∀ φ, 0 ≤ (H φ φ).re)
    (hdef : ∀ φ ∈ kFiniteLeviProduct π, H φ φ = 0 → φ = 0)
    (μ : Measure (unitaryCompact F N)) [μ.IsHaarMeasure] {s : Fin B.length → ℂ}
    {f : inducedKFinite π s} (hf : f ≠ 0) :
    0 < (∫ k, H (slice B s (f : Langlands.GeneralLinear N F → ℂ) k)
      (slice B s (f : Langlands.GeneralLinear N F → ℂ) k) ∂μ).re := by
  have hc : compactRestriction f ≠ 0 := fun h =>
    hf (compactRestriction_injective s (h.trans (map_zero _).symm))
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : unitaryCompact F N,
      slice B s (f : Langlands.GeneralLinear N F → ℂ) k₀ ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hc (funext fun k => hall k)
  have him : ∀ k : unitaryCompact F N,
      (H (slice B s (f : Langlands.GeneralLinear N F → ℂ) k)
        (slice B s (f : Langlands.GeneralLinear N F → ℂ) k)).im = 0 := by
    intro k
    have h := congrArg Complex.im (hherm (slice B s (f : Langlands.GeneralLinear N F → ℂ) k)
      (slice B s (f : Langlands.GeneralLinear N F → ℂ) k))
    rw [Complex.conj_im] at h
    linarith
  have hpos₀ : 0 < (H (slice B s (f : Langlands.GeneralLinear N F → ℂ) k₀)
      (slice B s (f : Langlands.GeneralLinear N F → ℂ) k₀)).re := by
    have hne : H (slice B s (f : Langlands.GeneralLinear N F → ℂ) k₀)
        (slice B s (f : Langlands.GeneralLinear N F → ℂ) k₀) ≠ 0 := fun h0 =>
      hk₀ (hdef _ (slice_mem_kFiniteLeviProduct f k₀) h0)
    have hre : (H (slice B s (f : Langlands.GeneralLinear N F → ℂ) k₀)
        (slice B s (f : Langlands.GeneralLinear N F → ℂ) k₀)).re ≠ 0 := fun h0 =>
      hne (Complex.ext h0 (him k₀))
    exact lt_of_le_of_ne (hnonneg _) (Ne.symm hre)
  have hint := integrable_pairing_integrand H μ f f
  have hcont := continuous_pairing_integrand H f f
  have hre : (∫ k, H (slice B s (f : Langlands.GeneralLinear N F → ℂ) k)
      (slice B s (f : Langlands.GeneralLinear N F → ℂ) k) ∂μ).re =
      ∫ k, (H (slice B s (f : Langlands.GeneralLinear N F → ℂ) k)
        (slice B s (f : Langlands.GeneralLinear N F → ℂ) k)).re ∂μ :=
    (integral_re hint).symm
  rw [hre, integral_pos_iff_support_of_nonneg (fun k => hnonneg _) hint.re]
  exact (isOpen_ne_fun (Complex.continuous_re.comp hcont) continuous_const).measure_pos μ
    ⟨k₀, hpos₀.ne'⟩

/-- The compact pairing on a subspace of `I(π, s)_K`, as an inner product core. -/
@[instance_reducible]
def pairingCore (H : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ)
    (hherm : ∀ φ ψ, conj (H ψ φ) = H φ ψ) (hnonneg : ∀ φ, 0 ≤ (H φ φ).re)
    (hdef : ∀ φ ∈ kFiniteLeviProduct π, H φ φ = 0 → φ = 0)
    (μ : Measure (unitaryCompact F N)) [μ.IsHaarMeasure] {s : Fin B.length → ℂ}
    (V : Submodule ℂ (inducedKFinite π s)) : InnerProductSpace.Core ℂ V where
  inner x y := ∫ k, H (slice B s ((x : inducedKFinite π s) : Langlands.GeneralLinear N F → ℂ) k)
    (slice B s ((y : inducedKFinite π s) : Langlands.GeneralLinear N F → ℂ) k) ∂μ
  conj_inner_symm x y := by
    rw [← integral_conj]
    congr 1
    funext k
    exact hherm _ _
  re_inner_nonneg x := by
    rw [← integral_re (integrable_pairing_integrand H μ _ _)]
    exact integral_nonneg fun k => hnonneg _
  add_left x y z := by
    rw [← integral_add (integrable_pairing_integrand H μ _ _)
      (integrable_pairing_integrand H μ _ _)]
    congr 1
    funext k
    have hs : slice B s (((x + y : V) : inducedKFinite π s) : Langlands.GeneralLinear N F → ℂ) k =
        slice B s ((x : inducedKFinite π s) : Langlands.GeneralLinear N F → ℂ) k +
          slice B s ((y : inducedKFinite π s) : Langlands.GeneralLinear N F → ℂ) k := by
      funext m
      simp [slice, mul_add]
    rw [hs, map_add, LinearMap.add_apply]
  smul_left x y r := by
    rw [← integral_const_mul]
    congr 1
    funext k
    have hs : slice B s (((r • x : V) : inducedKFinite π s) : Langlands.GeneralLinear N F → ℂ) k =
        r • slice B s ((x : inducedKFinite π s) : Langlands.GeneralLinear N F → ℂ) k := by
      funext m
      simp only [slice, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hs, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  definite x hx := by
    by_contra hne
    have hne' : (x : inducedKFinite π s) ≠ 0 := fun h => hne (Subtype.ext h)
    have := pairing_self_re_pos H hherm hnonneg hdef μ hne'
    have hx' : (∫ k, H (slice B s ((x : inducedKFinite π s) : Langlands.GeneralLinear N F → ℂ) k)
        (slice B s ((x : inducedKFinite π s) : Langlands.GeneralLinear N F → ℂ) k) ∂μ) = 0 := hx
    rw [hx', Complex.zero_re] at this
    exact lt_irrefl _ this

/-- On a finite-dimensional space with an inner product core, a linear functional is bounded
by the core: `|ℓ x|² ≤ C re ⟨x, x⟩`. -/
theorem exists_sq_le_core {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (c : InnerProductSpace.Core ℂ E) (ℓ : E →ₗ[ℂ] ℂ) :
    ∃ C : ℝ, ∀ x, ‖ℓ x‖ ^ 2 ≤ C * (c.inner x x).re := by
  let _ : InnerProductSpace.Core ℂ E := c
  let _ : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let _ : NormedSpace ℂ E := InnerProductSpace.Core.toNormedSpace (𝕜 := ℂ)
  let L := LinearMap.toContinuousLinearMap ℓ
  refine ⟨‖L‖ ^ 2, fun x => ?_⟩
  have h1 : ‖ℓ x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
  have h2 : ‖x‖ ^ 2 = (c.inner x x).re := by
    have h₁ : ‖x‖ ^ 2 = √((c.inner x x).re) ^ 2 := rfl
    rw [h₁]
    exact Real.sq_sqrt (c.re_inner_nonneg x)
  calc ‖ℓ x‖ ^ 2 ≤ (‖L‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ‖L‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ _
    _ = ‖L‖ ^ 2 * (c.inner x x).re := by rw [h2]

/-- On a finite-dimensional space of `K`-finite vectors, a point value of the slices is
bounded by the compact pairing. -/
theorem exists_sq_le_pairing (H : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ)
    (hherm : ∀ φ ψ, conj (H ψ φ) = H φ ψ) (hnonneg : ∀ φ, 0 ≤ (H φ φ).re)
    (hdef : ∀ φ ∈ kFiniteLeviProduct π, H φ φ = 0 → φ = 0)
    (μ : Measure (unitaryCompact F N)) [μ.IsHaarMeasure] {s : Fin B.length → ℂ}
    (V : Submodule ℂ (inducedKFinite π s)) [FiniteDimensional ℂ V]
    (k₀ : unitaryCompact F N) (m₀ : B.Levi F) :
    ∃ C : ℝ, ∀ x ∈ V, ‖slice B s ((x : inducedKFinite π s) : Langlands.GeneralLinear N F → ℂ)
        k₀ m₀‖ ^ 2 ≤
      C * (∫ k, H (slice B s ((x : inducedKFinite π s) : Langlands.GeneralLinear N F → ℂ) k)
        (slice B s ((x : inducedKFinite π s) : Langlands.GeneralLinear N F → ℂ) k) ∂μ).re := by
  let ℓ : V →ₗ[ℂ] ℂ := (LinearMap.proj m₀).comp ((sliceAtOne B s).comp
    (((Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k₀ : _)).comp
      (inducedKFinite π s).subtype).comp V.subtype))
  obtain ⟨C, hC⟩ := exists_sq_le_core (pairingCore H hherm hnonneg hdef μ V) ℓ
  refine ⟨C, fun x hx => ?_⟩
  have hℓ : ℓ ⟨x, hx⟩ =
      slice B s ((x : inducedKFinite π s) : Langlands.GeneralLinear N F → ℂ) k₀ m₀ := by
    simp only [ℓ, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [← slice_eq_sliceAtOne]
    rfl
  rw [← hℓ]
  exact hC ⟨x, hx⟩

end Langlands.NormalizedIntertwining.Archimedean
