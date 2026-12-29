import Langlands.Representation.RealReductive.SubgroupCharacterDifferentialStatement
import Langlands.Representation.RealReductive.AdjointExponential
import Langlands.Representation.RealReductive.ProductExpChart
import Langlands.Analysis.OneParameterExponential

/-! # Linearizing a continuous unitary character on one-parameter subgroups -/

noncomputable section
set_option autoImplicit false

open Filter Topology Langlands.LinearLieGroup Langlands.Analysis.OneParameter

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

namespace SubgroupFrequency

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {U : Subgroup G}

private theorem product_limit (X Y : R.lieAlgebra) :
    Tendsto (fun n : ℕ => (R.exp ((n : ℝ)⁻¹ • X) * R.exp ((n : ℝ)⁻¹ • Y)) ^ n)
      atTop (𝓝 (R.exp (X + Y))) := by
  have h := Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding
  apply h.tendsto_nhds_iff.mpr
  simpa only [Function.comp_def, map_pow, map_mul, Units.val_pow_eq_pow_val,
    Units.val_mul, R.coe_toUnits_exp] using! tendsto_exp_mul_exp_pow (X : A) (Y : A)

private def generators (R : RealReductiveGroup A G) (hU : IsClosed (U : Set G)) :
    Submodule ℝ R.lieAlgebra where
  carrier := {X | ∀ t : ℝ, R.exp (t • X) ∈ U}
  zero_mem' := fun _ => by simp [R.exp_zero]
  smul_mem' := fun c {_} hX t => by rw [smul_smul]; exact hX _
  add_mem' := by
    intro X Y hX hY t
    rw [smul_add]
    apply hU.mem_of_tendsto (product_limit (t • X) (t • Y))
    filter_upwards with n
    simp only [smul_smul]
    exact U.pow_mem (U.mul_mem (hX _) (hY _)) _

variable {hU : IsClosed (U : Set G)} {χ : U →* ℂˣ}

private def path (X : generators R hU) (t : ℝ) : U := ⟨R.exp (t • X.val), X.prop t⟩

private theorem frequency (hc : Continuous (fun g => (χ g : ℂ))) (hu : ∀ g, ‖(χ g : ℂ)‖ = 1)
    (X : generators R hU) : ∃ r : ℝ, ∀ t : ℝ,
      (χ (path X t) : ℂ) = NormedSpace.exp (t • ((r : ℂ) * Complex.I)) := by
  have hp : Continuous (path X) :=
    (R.continuous_exp.comp (continuous_id.smul (continuous_const (y := X.val)))).subtype_mk _
  have h₀ : path X 0 = 1 := Subtype.ext (by simp [path, R.exp_zero])
  have ha (s t : ℝ) : path X (s + t) = path X s * path X t :=
    Subtype.ext (R.exp_add_smul X.val s t)
  obtain ⟨z, hz, -⟩ := exists_exp_of_continuous_add_mul (fun t => (χ (path X t) : ℂ))
    (hc.comp hp) (by simp [h₀]) (fun s t => by simp [ha])
  have h := hu (path X 1)
  rw [hz, one_smul, ← Complex.exp_eq_exp_ℂ, Complex.norm_exp, Real.exp_eq_one_iff] at h
  have he := Complex.re_add_im z
  rw [h, Complex.ofReal_zero, zero_add] at he
  exact ⟨z.im, fun t => by rw [he, hz]⟩

private theorem exp_deriv (z : ℂ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • z)) z 0 := by
  simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) z 0

private theorem unique {r s : ℝ}
    (h : ∀ t : ℝ, NormedSpace.exp (t • ((r : ℂ) * Complex.I)) =
      NormedSpace.exp (t • ((s : ℂ) * Complex.I))) : r = s := by
  have hd := exp_deriv ((r : ℂ) * Complex.I)
  simp only [h] at hd
  exact Complex.ofReal_injective
    (mul_right_cancel₀ Complex.I_ne_zero (hd.unique (exp_deriv _)))

private theorem freq_linear (hc : Continuous (fun g => (χ g : ℂ)))
    (f : generators R hU → ℝ)
    (hf : ∀ X t, (χ (path X t) : ℂ) = NormedSpace.exp (t • ((f X : ℂ) * Complex.I))) :
    ∃ l : R.lieAlgebra →ₗ[ℝ] ℝ, ∀ X : generators R hU, l X.val = f X := by
  have add (X Y : generators R hU) : f (X + Y) = f X + f Y := by
    apply unique
    intro t
    rw [← hf, Complex.ofReal_add, add_mul, smul_add]
    let p (n : ℕ) : U := (path X ((n : ℝ)⁻¹ * t) * path Y ((n : ℝ)⁻¹ * t)) ^ n
    have hp : Tendsto p atTop (𝓝 (path (X + Y) t)) := by
      rw [tendsto_subtype_rng]
      simpa only [p, path, Subgroup.coe_pow, Subgroup.coe_mul, Submodule.coe_add,
        smul_add, smul_smul] using product_limit (t • X.val) (t • Y.val)
    have h := (hc.tendsto _).comp hp
    simp only [Function.comp_def, p, map_pow, map_mul, Units.val_pow_eq_pow_val,
      Units.val_mul, hf] at h
    rw [hf]
    have h' := tendsto_exp_mul_exp_pow (t • ((f X : ℂ) * Complex.I)) (t • ((f Y : ℂ) * Complex.I))
    simp only [smul_smul] at h'
    exact tendsto_nhds_unique h h'
  have smul (c : ℝ) (X : generators R hU) : f (c • X) = c • f X := by
    apply unique
    intro t
    have he : path (c • X) t = path X (t * c) := Subtype.ext (by simp [path, smul_smul])
    rw [← hf, he, hf]
    simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
  let φ : generators R hU →ₗ[ℝ] ℝ := { toFun := f, map_add' := add, map_smul' := smul }
  obtain ⟨l, hl⟩ := φ.exists_extend
  exact ⟨l, fun X => DFunLike.congr_fun hl X⟩

private theorem kill (l : R.lieAlgebra →ₗ[ℝ] ℝ)
    (h : ∀ X : generators R hU, ∀ t, (χ (path X t) : ℂ) =
      NormedSpace.exp (t • ((l X.val : ℂ) * Complex.I)))
    (X Y : generators R hU) : l ⁅X.val, Y.val⁆ = 0 := by
  have he (s : ℝ) : l (R.adjoint (R.exp (s • X.val)) Y.val) = l Y.val := by
    let g := path X s
    have eq (t : ℝ) : R.exp (t • R.adjoint g.val Y.val) = ↑(g * path Y t * g⁻¹) := by
      rw [← map_smul, R.exp_adjoint_eq]
      rfl
    let Z : generators R hU := ⟨R.adjoint g.val Y.val, fun t => by
      rw [eq]; exact (g * path Y t * g⁻¹).prop⟩
    change l Z.val = l Y.val
    apply unique
    intro t
    have hpath : path Z t = g * path Y t * g⁻¹ := Subtype.ext (eq t)
    rw [← h Z, ← h Y, hpath, map_mul, map_mul, map_inv, mul_comm (χ g),
      mul_assoc, mul_inv_cancel, mul_one]
  have hd := l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (R.hasDerivAt_adjoint_exp_smul_apply X.val Y.val 0)
  simp only [zero_smul, R.exp_zero, map_one] at hd
  change HasDerivAt (fun s : ℝ => l (R.adjoint (R.exp (s • X.val)) Y.val))
    (l ⁅X.val, Y.val⁆) 0 at hd
  simp only [he] at hd
  exact hd.unique (hasDerivAt_const _ _)

end SubgroupFrequency

open SubgroupFrequency

theorem subgroupCharacterDifferential : SubgroupCharacterDifferential.{u,v} := by
  intro A _ _ _ _ _ G _ _ _ R U χ hU hc hu
  choose f hf using frequency (R := R) (hU := hU) hc hu
  obtain ⟨l, hl⟩ := freq_linear hc f hf
  have he (X : generators R hU) (t : ℝ) : (χ (path X t) : ℂ) =
      NormedSpace.exp (t • ((l X.val : ℂ) * Complex.I)) := by rw [hl, hf]
  refine ⟨l, ?_, fun X Y hX hY => kill l he ⟨X, hX⟩ ⟨Y, hY⟩⟩
  intro X a ha
  let Z : generators R hU := ⟨X, fun t => by rw [← ha]; exact (a t).prop⟩
  have eq (t : ℝ) : (χ (a t) : ℂ) = NormedSpace.exp (t • ((l X : ℂ) * Complex.I)) := by
    rw [show a t = path Z t from Subtype.ext (ha t)]
    exact he Z t
  constructor
  · intro t
    rw [eq, Complex.exp_eq_exp_ℂ, Complex.real_smul]
  · simp only [eq]
    exact exp_deriv _

end Langlands.RealReductive.RealReductiveGroup
