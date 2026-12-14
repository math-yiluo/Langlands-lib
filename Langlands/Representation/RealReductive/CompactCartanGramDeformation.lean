import Langlands.Representation.RealReductive.CompactCartanGramWords
import Langlands.Representation.RealReductive.CompactCartanVermaSimple
import Langlands.Representation.RealReductive.CompactCartanImaginaryParameter

/-! # Deforming the Hermitian form of a lowest Verma module -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Filter Zuckerman
open scoped TensorProduct ComplexConjugate _root_.Topology
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The factor on each root operator along the parameter ray. -/
def gramScale (t : ℝ) : ℂ := ((1 + t ^ 2 : ℝ) : ℂ)⁻¹

theorem gramScale_ne_zero (t : ℝ) : gramScale t ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))

theorem continuous_gramScale : Continuous gramScale := by
  unfold gramScale
  exact (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2)).inv₀
    (fun t => Complex.ofReal_ne_zero.mpr (by positivity))

theorem tendsto_gramScale : Tendsto gramScale atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => 1 + t ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_left zero_le_one)
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
  unfold gramScale
  simpa [Function.comp_def] using
    (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp ht)

private theorem signedLimit_gramScale (s a : ℝ) (z b : ℂ) (ha : 0 < s * a)
    (hz : z.re = 0) (hp : 0 < z.im) :
    SignedLimit atTop s True (fun t : ℝ => gramScale t * (gramScale t *
      (-Complex.I * (a : ℂ) * (((1 + t ^ 2) ^ 2 : ℝ) • z + b)))) := by
  have he : (fun t : ℝ => gramScale t * (gramScale t *
      (-Complex.I * (a : ℂ) * (((1 + t ^ 2) ^ 2 : ℝ) • z + b)))) =
      fun t => (↑(a * z.im) : ℂ) + gramScale t ^ 2 * (-Complex.I * a * b) := by
    funext t
    have hi : z = ↑z.im * Complex.I := by apply Complex.ext <;> simp [hz]
    have hn : ((1 + t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_mul]
    have hm : -Complex.I * (a : ℂ) * z = a * (z.im : ℂ) := by
      conv_lhs => rw [hi]
      linear_combination -(a : ℂ) * (z.im : ℂ) * Complex.I_mul_I
    unfold gramScale
    field_simp
    linear_combination ((1 + t ^ 2 : ℝ) : ℂ) ^ 2 * hm
  rw [he]
  refine ⟨continuous_const.add ((continuous_gramScale.pow 2).mul continuous_const),
    a * z.im, ?_, fun _ => by rw [← mul_assoc]; exact mul_pos ha hp, fun h => (h trivial).elim⟩
  simpa using (tendsto_const_nhds (x := (↑(a * z.im) : ℂ)) (f := atTop (α := ℝ))).add
    ((tendsto_gramScale.pow 2).mul_const (-Complex.I * a * b))

private theorem scaled_lie {U : Type*} [AddCommGroup U] [Module ℂ U]
    (c : ℂ) (F E : Module.End ℂ U) : ⁅c • F, c • E⁆ = c • c • ⁅F, E⁆ := by
  rw [smul_lie (R := ℂ) c F (c • E), lie_smul (R := ℂ) c F E]

private theorem nested_smul {U : Type*} [AddCommGroup U] [Module ℂ U]
    (c z b : ℂ) (v : U) : c • c • z • b • v = (c * (c * (z * b))) • v := by
  rw [mul_smul, mul_smul, mul_smul]

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {X₀ : 𝔱} {lam : 𝔱 →ₗ[ℝ] ℂ}

/-- The deformed Harish-Chandra parameter, with the original value at zero. -/
def gramParameter (lam : 𝔱 →ₗ[ℝ] ℂ) (t : ℝ) := (1 + t ^ 2) ^ 2 • lam

local notation "V" t:max => R.CompactCartanLowestVerma Δ X₀ (gramParameter lam t)
local notation "D" t:max => R.compactCartanLowestVermaAction Δ X₀ (gramParameter lam t)
local notation "x" t:max => R.compactCartanLowestVermaUnit Δ X₀ (gramParameter lam t)

set_option maxHeartbeats 800000 in
theorem IsGramRootFamily.operators {E : Δ → R.complexLieAlgebra} (h : R.IsGramRootFamily E)
    (ht : R.IsCompactCartan 𝔱) (hd : R.IsPositiveSystem 𝔱 Δ)
    (hΔ : Δ = R.positiveRootsOf 𝔱 X₀) (him : ∀ X, (lam X).re = 0)
    (hs : R.IsStrictlyDominant 𝔱 Δ lam)
    {B : ∀ t : ℝ, V t →ₗ[ℂ] V t →ₗ⋆[ℂ] ℂ}
    (hB : ∀ t, R.IsNormalizedLowestVermaForm Δ X₀ (gramParameter lam t) (B t)) :
    GramOperators atTop (fun i : Δ => R.vermaRootSign i.val) B (fun t => x t)
      (fun t i => gramScale t • (D t) (E i))
      (fun t i => gramScale t • (D t) (-R.complexLieConj (E i))) where
  hermitian t := (hB t).1.1
  unit t := (hB t).2
  adjoint t i y z := by
    simp only [LinearMap.smul_apply, map_smul, map_smulₛₗ, map_neg, LinearMap.neg_apply,
      (hB t).1.2, gramScale, map_inv₀, Complex.conj_ofReal]
  kill t i := by
    have hk := (R.compactCartanLowestVermaAction_unit hΔ (gramParameter lam t)).1
    rw [LinearMap.smul_apply, hk i.val i.property _ (h.lowering_mem ht hd i), smul_zero]
  same i w := by
    obtain ⟨a, ha, hb⟩ := h.bracket i
    let H := R.corootVector 𝔱 i.val
    let b := ((rho Δ) H + (w.map Subtype.val).sum H)
    refine ⟨_, signedLimit_gramScale _ a (lam H) b ha (him H) (hs i.val i.property), ?_⟩
    intro t
    have hx : x t ∈ R.compactCartanWeightSpace (D t) (gramParameter lam t + rho Δ) :=
      R.mem_compactCartanWeightSpace_iff_complex.mpr
        (R.compactCartanLowestVermaAction_unit hΔ (gramParameter lam t)).2.1
    have hw := R.mem_compactCartanWeightSpace.mp (h.weight hx (gramScale t) w) H
    have htens : (-Complex.I * (a : ℂ)) ⊗ₜ[ℝ] (H : R.lieAlgebra) =
        (-Complex.I * (a : ℂ)) • ((1 : ℂ) ⊗ₜ[ℝ] (H : R.lieAlgebra)) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [scaled_lie, ← LieHom.map_lie, hb, htens, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, hw]
    simp only [gramParameter, LinearMap.add_apply, LinearMap.smul_apply, b, add_assoc]
    exact nested_smul _ _ _ _
  other i j hij := by
    obtain ⟨a, k, hk⟩ := h.mixed ht hd i j hij
    refine ⟨fun t => gramScale t * a, k, continuous_gramScale.mul continuous_const,
      by simpa using tendsto_gramScale.mul_const a, ?_⟩
    rcases hk with hk | hk
    · left
      intro t
      rw [scaled_lie, ← LieHom.map_lie, hk, map_smul, smul_smul, smul_smul,
        smul_smul, mul_right_comm]
    · right
      intro t
      rw [scaled_lie, ← LieHom.map_lie, hk, map_smul, smul_smul, smul_smul,
        smul_smul, mul_right_comm]

end Langlands.RealReductive.RealReductiveGroup
