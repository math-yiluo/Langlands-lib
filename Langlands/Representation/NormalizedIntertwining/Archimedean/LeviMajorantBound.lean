import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviWeightBound
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviCurve
import Langlands.Representation.NormalizedIntertwining.Archimedean.TransferCombinatorics
import Langlands.Covering.KazhdanPatterson.BlockUnipotentLifts

/-!
# Bounds for the block Levi majorant of a principal series vector

For a block shape `B` of `N`, a principal series `I(π, s̃)` of `GL_N(F)` on the singleton shape
with the refined parameter `s̃ = s ∘ block`, a `K`-finite vector `f` and a word `D` of directions
of the compact block Levi `K_M`, the majorant `G_D(h) = sup_{y ∈ K_M} |R(D)(R(h) f)(y)|` is
invariant under left translation by the unipotent radical `U_B`, and on `m u κ` it is bounded by
`C ∏_i |det m_i|_F^{Re s_i + ρ_i} ‖m‖_H^{c₁}` with an exponent `c₁` independent of `s` and `f`.
See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape

variable {F : Type} [RCLike F] {N : ℕ}

/-- A function invariant on the left under the upper unitriangular group has right translates by
`u h` and by `h`, `u ∈ U_B`, that agree on the compact block Levi. -/
theorem rightTranslation_unipotent_mul_eqOn (B : BlockShape N)
    {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ∀ v ∈ upperUnipotent N F, ∀ g, f (v * g) = f g) {u : Langlands.GeneralLinear N F}
    (hu : u ∈ B.unipotentSubgroup F) (h : Langlands.GeneralLinear N F) :
    Set.EqOn (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (u * h) f)
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) h f) (compactLevi F B) := by
  rintro _ ⟨k, rfl⟩
  have hc := B.unipotentSubgroup_le_upperUnipotent
    (PrincipalSeries.leviEmbedding_conj_mem_unipotentSubgroup
      (fun i => (k i : Langlands.GeneralLinear (B.size i) F)) hu)
  change f (B.leviEmbedding F (fun i => (k i : Langlands.GeneralLinear (B.size i) F)) * (u * h)) =
    f (B.leviEmbedding F (fun i => (k i : Langlands.GeneralLinear (B.size i) F)) * h)
  rw [← hf _ hc (B.leviEmbedding F (fun i => (k i : Langlands.GeneralLinear (B.size i) F)) * h)]
  congr 1
  group

/-- The block Levi majorant of a vector of an induced representation on the singleton shape is
invariant under left translation by the unipotent radical `U_B`. -/
theorem leviSupMajorant_unipotent_mul (B : BlockShape N) {D : List (Matrix (Fin N) (Fin N) F)}
    (hD : ∀ X ∈ D, X ∈ compactLeviDirections B) {π : Blocks F (singletons N)}
    {s : Fin (singletons N).length → ℂ} {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedSpace π s) {u : Langlands.GeneralLinear N F}
    (hu : u ∈ B.unipotentSubgroup F) (h : Langlands.GeneralLinear N F) :
    leviSupMajorant F B D f (u * h) = leviSupMajorant F B D f h := by
  have hinv : ∀ v ∈ upperUnipotent N F, ∀ g, f (v * g) = f g := by
    intro v hv g
    have hv' : v ∈ (singletons N).unipotentSubgroup F := by
      rw [singletons_unipotentSubgroup]
      exact hv
    exact (hf.2 []).1 v hv' g
  have hsm : ∀ g : Langlands.GeneralLinear N F, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g f) := fun g =>
    (rightTranslation_mem_inducedSpace hf g).1
  have heq := iteratedRightDerivative_eqOn_compactLevi B (hsm (u * h)) (hsm h)
    (rightTranslation_unipotent_mul_eqOn B hinv hu h) D hD
  unfold leviSupMajorant
  congr 1
  exact Set.image_congr fun y hy => by rw [heq hy]

/-- The right derivatives of `K`-finite vectors of `I(π, s)` are `K`-finite vectors of `I(π, s)`. -/
theorem rightDerivative_mem_inducedKFinite {B : BlockShape N} {π : Blocks F B}
    {s : Fin B.length → ℂ} {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ inducedKFinite π s)
    (X : Matrix (Fin N) (Fin N) F) :
    rightDerivative (matrixModel F N) X f ∈ inducedKFinite π s :=
  ⟨rightDerivative_mem_inducedSpace hf.1 X,
    rightDerivative_mem_kFiniteVectors (inducedSpace π s) (unitaryCompact F N) (fun _ hg => hg.1)
      (fun k _ _ hg => rightTranslation_mem_inducedSpace hg k) hf X⟩

/-- The block Levi majorant of a `K`-finite vector of a principal series on the singleton shape,
with the refined parameter `s ∘ block`, is bounded on `m u κ` by
`C ∏_i |det m_i|_F^{Re s_i + ρ_i} ‖m‖_H^{2|D| + c₂}`, where `c₂` depends only on `B` and the
growth exponents `α` of the inducing characters. -/
theorem exists_leviSupMajorant_le (B : BlockShape N) {π : Blocks F (singletons N)}
    (χ : ∀ l, Langlands.GeneralLinear ((singletons N).size l) F → ℂ) (hχ1 : ∀ l, χ l 1 = 1)
    (hχ : ∀ l, ∀ φ ∈ (π l).KFinite, ∃ c : ℂ, φ = c • χ l)
    {Cχ : ℝ} {α : Fin N → ℝ}
    (hgrowth : ∀ (a : Fin N → Fˣ) l, ‖χ l (singletonLevi F a l)‖ ≤ Cχ * ‖(a l : F)‖ ^ α l) :
    ∃ c₂ : ℝ, ∀ D : List (Matrix (Fin N) (Fin N) F), (∀ X ∈ D, X ∈ compactLeviDirections B) →
      ∀ (s : Fin B.length → ℂ) {f : Langlands.GeneralLinear N F → ℂ},
      f ∈ inducedKFinite π (singletonParameter B s) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : B.Levi F) (u κ : Langlands.GeneralLinear N F),
        u ∈ B.unipotentSubgroup F → κ ∈ unitaryCompact F N →
        leviSupMajorant F B D f (B.leviEmbedding F m * u * κ) ≤
          C * ((∏ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) ^
              ((s i).re + blockHalfExponent B.size i)) *
            unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) ^
              (((2 * D.length : ℕ) : ℝ) + c₂)) := by
  obtain ⟨CW, hCW1, hCW⟩ := exists_borelWeight_le (F := F) B
  obtain ⟨CK, hCK1, hCK⟩ := exists_norm_unitaryCompact_le (F := F) N
  set c₂ : ℝ := (Module.finrank ℝ F : ℝ) * ∑ l, (|blockHalfExponent (singletons N).size l -
    blockHalfExponent B.size (B.coordinateBlock l)| + |α l|) with hc₂
  refine ⟨c₂, fun D hD s f hf => ?_⟩
  have hw : ∀ g ∈ inducedKFinite π (singletonParameter B s), ∃ C, ∀ z, ‖g z‖ ≤ C * borelWeight
      (fun l => (singletonParameter B s l).re + blockHalfExponent (singletons N).size l)
      (fun l => |α l|) z :=
    fun g hg => exists_norm_le_borelWeight χ hχ1 hχ hgrowth hg
  obtain ⟨C₀, hC₀, hbound⟩ := exists_bound_iteratedRightDerivative_adjointInv
    (S := inducedKFinite π (singletonParameter B s)) (fun g hg => hg.1.1)
    (fun g hg X => rightDerivative_mem_inducedKFinite hg X) (borelWeight_nonneg _ _) hw D f hf
  have hCK0 : 0 ≤ CK := by linarith
  refine ⟨C₀ * CK ^ (2 * D.length) * CW ^ c₂,
    mul_nonneg (mul_nonneg hC₀ (pow_nonneg hCK0 _)) (Real.rpow_nonneg (by linarith) _),
    fun m u κ hu hκ => ?_⟩
  have hu' : B.leviEmbedding F m * u * κ =
      (B.leviEmbedding F m * u * (B.leviEmbedding F m)⁻¹) * (B.leviEmbedding F m * κ) := by
    group
  rw [hu', leviSupMajorant_unipotent_mul B hD hf.1
    (PrincipalSeries.leviEmbedding_conj_mem_unipotentSubgroup m hu)]
  set H := unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) with hH
  have hH1 : 1 ≤ H := one_le_unitHeight _
  have hHpos : 0 < H := by linarith
  apply leviSupMajorant_le
  intro y hy
  have hyz : iteratedRightDerivative F D (Whittaker.rightTranslation ℂ
      (Langlands.GeneralLinear N F) (B.leviEmbedding F m * κ) f) y =
      iteratedRightDerivative F (D.map (adjointInv (B.leviEmbedding F m * κ))) f
        (y * (B.leviEmbedding F m * κ)) := by
    rw [iteratedRightDerivative_rightTranslation hf.1.1]
    rfl
  rw [hyz]
  refine (hbound _ _).trans ?_
  have hn1 : ‖((B.leviEmbedding F m * κ : Langlands.GeneralLinear N F) :
      Matrix (Fin N) (Fin N) F)‖ ≤ H * CK := by
    rw [Units.val_mul]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (norm_val_le_unitHeight _) (hCK κ hκ) (norm_nonneg _) (by linarith))
  have hn2 : ‖(((B.leviEmbedding F m * κ)⁻¹ : Langlands.GeneralLinear N F) :
      Matrix (Fin N) (Fin N) F)‖ ≤ CK * H := by
    rw [mul_inv_rev, Units.val_mul]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (hCK _ (inv_mem hκ)) (norm_inv_le_unitHeight _) (norm_nonneg _) hCK0)
  have hpow : (‖((B.leviEmbedding F m * κ : Langlands.GeneralLinear N F) :
      Matrix (Fin N) (Fin N) F)‖ * ‖(((B.leviEmbedding F m * κ)⁻¹ : Langlands.GeneralLinear N F) :
      Matrix (Fin N) (Fin N) F)‖) ^ D.length ≤ (CK ^ 2 * H ^ 2) ^ D.length := by
    refine pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ _
    calc _ ≤ (H * CK) * (CK * H) := mul_le_mul hn1 hn2 (norm_nonneg _) (by positivity)
      _ = CK ^ 2 * H ^ 2 := by ring
  have hW := hCW (fun i => (s i).re + blockHalfExponent B.size i)
    (fun l => blockHalfExponent (singletons N).size l -
      blockHalfExponent B.size (B.coordinateBlock l))
    (fun l => |α l|) (fun l => abs_nonneg _) m hy hκ
  have heqW : borelWeight
      (fun l => (singletonParameter B s l).re + blockHalfExponent (singletons N).size l)
      (fun l => |α l|) (y * (B.leviEmbedding F m * κ)) =
      borelWeight (fun l => (fun i => (s i).re + blockHalfExponent B.size i)
          (B.coordinateBlock l) + (fun l => blockHalfExponent (singletons N).size l -
            blockHalfExponent B.size (B.coordinateBlock l)) l)
        (fun l => |α l|) (y * B.leviEmbedding F m * κ) := by
    rw [mul_assoc]
    congr 1
    funext l
    simp only [singletonParameter]
    ring
  rw [heqW]
  calc _ ≤ C₀ * (CK ^ 2 * H ^ 2) ^ D.length *
        ((∏ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) ^
          ((s i).re + blockHalfExponent B.size i)) * (CW * H) ^ c₂) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow hC₀) hW (borelWeight_nonneg _ _ _)
          (mul_nonneg hC₀ (by positivity))
    _ = _ := by
        rw [Real.mul_rpow (by linarith) hHpos.le, Real.rpow_add hHpos, Real.rpow_natCast]
        ring

end Langlands.NormalizedIntertwining.Archimedean
