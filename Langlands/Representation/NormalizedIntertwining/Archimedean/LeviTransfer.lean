import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactRestriction
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviDerivative
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviIwasawa

/-!
# Transfer of parabolically induced functions along blockwise maps

Let `F = ℝ` or `ℂ`, `B` a block shape of `N`, `s` exponents and `δ` blocks of `B`. Given a
space `S` of smooth, `K`-finite, left `U_P`-invariant functions on `GL_N(F)` whose slices lie in
sums of products of functions from spaces `U_i`, and linear maps `L_i` of functions on
`GL_{N_i}(F)` that map `U_i` to the `K_i`-finite vectors of `δ_i` compatibly with right
translation by `K_i` and with right derivatives, this file constructs the transfer
`Ψ(h)(x) = χ_s(m(x)) · (⊗_i L_i)(slice_{κ(x)} h)(m(x))` and proves that it maps `S` into the
`K`-finite vectors of `I(δ, s)`, compatibly with right translation by `K` and with right
derivatives. See the paired Markdown.
-/

noncomputable section

open Matrix
open scoped Manifold ContDiff Matrix.Norms.Operator NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

namespace LeviTensor

variable {F : Type} [RCLike F]

/-! ### Determinant characters -/

section DetCharacter

theorem contDiff_det_field {n : ℕ} :
    ContDiff ℝ ∞ (fun X : Matrix (Fin n) (Fin n) F => X.det) := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact ContDiff.sum fun σ _ => contDiff_const.mul
    (contDiff_prod fun i _ => contDiff_matrixEntry _ _)

variable (F) in
/-- `g ↦ |det g|_F^z` on `GL_n(F)`. -/
def detCharacter (n : ℕ) (z : ℂ) (g : Langlands.GeneralLinear n F) : ℂ :=
  ((((normalizedDeterminantAbs F n g : ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℂ) ^ z

theorem contMDiff_detCharacter (n : ℕ) (z : ℂ) :
    ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ (detCharacter F n z) := by
  refine contMDiff_of_contDiffOn
    (ψ := fun X : Matrix (Fin n) (Fin n) F => ((‖X.det‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ^ z)
    ?_ fun g => ?_
  · intro X hX
    refine ContDiffAt.contDiffWithinAt ?_
    have hdet : X.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det X).mp hX).ne_zero
    have hnorm : ContDiffAt ℝ ∞ (fun Y : Matrix (Fin n) (Fin n) F => ‖Y.det‖) X :=
      (contDiffAt_norm F hdet).comp X contDiff_det_field.contDiffAt
    exact ComplexPrincipalSeriesExtension.contDiffAt_ofReal_cpow (hnorm.pow _)
      (pow_pos (norm_pos_iff.mpr hdet) _) z
  · simp only [detCharacter, normalizedDeterminantAbs_apply]

theorem detCharacter_mul (n : ℕ) (z : ℂ) (g h : Langlands.GeneralLinear n F) :
    detCharacter F n z (g * h) = detCharacter F n z g * detCharacter F n z h := by
  simp only [detCharacter, map_mul, Units.val_mul, NNReal.coe_mul, Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) z

theorem detCharacter_ne_zero (n : ℕ) (z : ℂ) (g : Langlands.GeneralLinear n F) :
    detCharacter F n z g ≠ 0 := by
  unfold detCharacter
  have hpos : (0 : ℝ) < (((normalizedDeterminantAbs F n g : ℝ≥0ˣ) : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne')]
  exact Complex.exp_ne_zero _

theorem norm_det_eq_one_of_mem {n : ℕ} {k : Langlands.GeneralLinear n F}
    (hk : k ∈ unitaryCompact F n) : ‖(k : Matrix (Fin n) (Fin n) F).det‖ = 1 := by
  have h := congrArg Matrix.det ((mem_unitaryCompact_iff F n k).mp hk)
  rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
    Matrix.det_one] at h
  have hn := congrArg norm h
  rw [norm_mul, norm_star, norm_one] at hn
  nlinarith [norm_nonneg (k : Matrix (Fin n) (Fin n) F).det]

theorem detCharacter_eq_one {n : ℕ} (z : ℂ) {k : Langlands.GeneralLinear n F}
    (hk : k ∈ unitaryCompact F n) : detCharacter F n z k = 1 := by
  simp only [detCharacter, normalizedDeterminantAbs_apply, norm_det_eq_one_of_mem hk, one_pow,
    Complex.ofReal_one, Complex.one_cpow]

variable {N : ℕ} {B : BlockShape N}

theorem inducingCharacter_eq_prodFun (s : Fin B.length → ℂ) :
    inducingCharacter B s =
      prodFun fun i => detCharacter F (B.size i) (s i + (blockHalfExponent B.size i : ℂ)) :=
  rfl

theorem inducingCharacter_mul (s : Fin B.length → ℂ) (m m' : B.Levi F) :
    inducingCharacter B s (m * m') = inducingCharacter B s m * inducingCharacter B s m' := by
  rw [inducingCharacter_eq_prodFun]
  simp only [prodFun, Pi.mul_apply, detCharacter_mul, Finset.prod_mul_distrib]

theorem mem_unitaryCompact_of_mem_leviCompact {q : B.Levi F} (hq : q ∈ leviCompact F B)
    (i : Fin B.length) : q i ∈ unitaryCompact F (B.size i) := by
  rw [leviCompact, Subgroup.mem_pi] at hq
  exact hq i (Set.mem_univ i)

theorem inducingCharacter_eq_one (s : Fin B.length → ℂ) {q : B.Levi F}
    (hq : q ∈ leviCompact F B) : inducingCharacter B s q = 1 := by
  rw [inducingCharacter_eq_prodFun]
  exact Finset.prod_eq_one fun i _ =>
    detCharacter_eq_one _ (mem_unitaryCompact_of_mem_leviCompact hq i)

theorem apply_leviEmbedding_eq (s : Fin B.length → ℂ) (f : Langlands.GeneralLinear N F → ℂ)
    (m : B.Levi F) :
    f (B.leviEmbedding F m) = inducingCharacter B s m * slice B s f 1 m := by
  simp only [slice, mul_one]
  rw [← mul_assoc, mul_inv_cancel₀ (inducingCharacter_ne_zero s m), one_mul]

end DetCharacter

/-! ### The parabolic and unipotent invariance -/

section Parabolic

variable {N : ℕ} {B : BlockShape N}

theorem eq_unipotent_mul_leviEmbedding (p : B.parabolic F) :
    ∃ u ∈ B.unipotentSubgroup F,
      (p : Langlands.GeneralLinear N F) = u * B.leviEmbedding F (B.leviProjection F p) := by
  refine ⟨((B.unipotentPart F p : B.parabolic F) : Langlands.GeneralLinear N F),
    Subgroup.mem_map_of_mem _ (B.unipotentPart F p).2, ?_⟩
  change (p : Langlands.GeneralLinear N F) =
    ((p * (B.leviInParabolic F (B.leviProjection F p))⁻¹ : B.parabolic F) :
      Langlands.GeneralLinear N F) * _
  rw [Subgroup.coe_mul, Subgroup.coe_inv, BlockShape.leviInParabolic_val, inv_mul_cancel_right]

theorem apply_parabolic_of_invariant {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ∀ u ∈ B.unipotentSubgroup F, ∀ g, f (u * g) = f g) (p : B.parabolic F) :
    f p = f (B.leviEmbedding F (B.leviProjection F p)) := by
  obtain ⟨u, hu, hp⟩ := eq_unipotent_mul_leviEmbedding p
  rw [hp, hf u hu]

/-- A left `U_P`-invariant function is recovered from its slices at the compact Iwasawa
factors: `f(x) = χ_s(m(x)) · slice_{κ(x)} f (m(x))`. -/
theorem apply_eq_slice_part (s : Fin B.length → ℂ) (κ : CompactFactor F N)
    {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ∀ u ∈ B.unipotentSubgroup F, ∀ g, f (u * g) = f g) (x : Langlands.GeneralLinear N F) :
    inducingCharacter B s (κ.leviPart B x) * slice B s f (κ.part x) (κ.leviPart B x) = f x := by
  obtain ⟨u, hu, hp⟩ := eq_unipotent_mul_leviEmbedding (κ.parabolicPart B x)
  simp only [slice]
  rw [← mul_assoc, mul_inv_cancel₀ (inducingCharacter_ne_zero s _), one_mul]
  conv_rhs => rw [← κ.parabolicPart_mul_part B x, hp, mul_assoc, hf u hu]
  rfl

theorem rightDerivative_invariant {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) {u : Langlands.GeneralLinear N F}
    (hu : ∀ g, f (u * g) = f g) (X : Matrix (Fin N) (Fin N) F) (g : Langlands.GeneralLinear N F) :
    rightDerivative (matrixModel F N) X f (u * g) = rightDerivative (matrixModel F N) X f g := by
  have h1 := hasDerivAt_mul_expCurve hf (u * g) X
  have h2 := hasDerivAt_mul_expCurve hf g X
  simp only [mul_assoc, hu] at h1
  exact h1.unique h2

theorem exists_linear_rightDerivative {n : ℕ}
    (U : Submodule ℂ (Langlands.GeneralLinear n F → ℂ))
    (hU : ∀ v ∈ U, ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ v) (Y : Matrix (Fin n) (Fin n) F) :
    ∃ D : (Langlands.GeneralLinear n F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear n F → ℂ),
      ∀ v ∈ U, D v = rightDerivative (matrixModel F n) Y v := by
  let D₀ : U →ₗ[ℂ] (Langlands.GeneralLinear n F → ℂ) :=
    { toFun := fun v => rightDerivative (matrixModel F n) Y v
      map_add' := fun v w => rightDerivative_add (hU _ v.2) (hU _ w.2) Y
      map_smul' := fun c v => by
        simp only [RingHom.id_apply]
        exact rightDerivative_smul (hU _ v.2) c Y }
  obtain ⟨D, hD⟩ := LinearMap.exists_extend D₀
  exact ⟨D, fun v hv => LinearMap.congr_fun hD ⟨v, hv⟩⟩

/-- The derivative of `t ↦ χ_s(μ(t))` along the Levi curve of `exp(t Z)` exists. -/
theorem exists_hasDerivAt_inducingCharacter (s : Fin B.length → ℂ)
    {Z : Matrix (Fin N) (Fin N) F} (hZ : Z.BlockTriangular B.coordinateBlock) :
    ∃ c : ℂ, HasDerivAt (fun t => inducingCharacter B s (leviExpCurve B hZ t)) c 0 := by
  have h := hasDerivAt_prodFun_mul_curve
    (w := fun i => detCharacter F (B.size i) (s i + (blockHalfExponent B.size i : ℂ)))
    (fun i => contMDiff_detCharacter _ _) 1 (fun i => hasDerivAt_leviExpCurve B hZ i)
    (leviExpCurve_zero B hZ)
  simp only [one_mul] at h
  exact ⟨_, h⟩

/-- The derivative of `t ↦ χ_s(m μ(t)) φ(m μ(t))` along the Levi curve of `exp(t Z)`. -/
theorem hasDerivAt_inducingCharacter_mul (s : Fin B.length → ℂ)
    {U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (hU : ∀ i, ∀ v ∈ U i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ v)
    {Z : Matrix (Fin N) (Fin N) F} (hZ : Z.BlockTriangular B.coordinateBlock)
    {D : ∀ i : Fin B.length, (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (hD : ∀ i, ∀ v ∈ U i, D i v = rightDerivative (matrixModel F (B.size i)) (diagBlock B Z i) v)
    {φ : B.Levi F → ℂ} (hφ : φ ∈ leviSpan U) (m : B.Levi F) {c : ℂ}
    (hc : HasDerivAt (fun t => inducingCharacter B s (leviExpCurve B hZ t)) c 0) :
    HasDerivAt (fun t => inducingCharacter B s (m * leviExpCurve B hZ t) *
        φ (m * leviExpCurve B hZ t))
      (inducingCharacter B s m * (c * φ m + ∑ i, coordApply i (D i) φ m)) 0 := by
  have h2 := hasDerivAt_leviSpan_mul_curve hU hD (fun i => hasDerivAt_leviExpCurve B hZ i)
    (leviExpCurve_zero B hZ) hφ m
  have h := (hc.mul h2).const_mul (inducingCharacter B s m)
  simp only [leviExpCurve_zero, mul_one,
    inducingCharacter_eq_one s (one_mem (leviCompact F B)), one_mul] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp only [inducingCharacter_mul, mul_assoc, Pi.mul_apply]

end Parabolic

/-! ### Transfer data and the transfer -/

variable (F) in
/-- The data for the transfer `Ψ`: a source space `S` of functions on `GL_N(F)`, spaces `U_i`
of functions on the blocks containing the slices, and blockwise linear maps `L_i` from `U_i` to
target spaces `V_i` of smooth functions, with the compatibilities used by the transfer. For the
induced representation `I(δ, s)` the targets are the `K_i`-finite vectors of the `δ_i`. -/
structure TransferData {N : ℕ} (B : BlockShape N) (s : Fin B.length → ℂ)
    (V : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)) where
  /-- The source space. -/
  S : Submodule ℂ (Langlands.GeneralLinear N F → ℂ)
  /-- The block spaces containing the slices. -/
  U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)
  /-- The blockwise maps. -/
  L : ∀ i : Fin B.length, (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
    (Langlands.GeneralLinear (B.size i) F → ℂ)
  smooth : ∀ h ∈ S, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ h
  translate : ∀ h ∈ S, ∀ k ∈ unitaryCompact F N,
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k h ∈ S
  derivative : ∀ h ∈ S, ∀ X : Matrix (Fin N) (Fin N) F, rightDerivative (matrixModel F N) X h ∈ S
  invariant : ∀ h ∈ S, ∀ u ∈ B.unipotentSubgroup F, ∀ g, h (u * g) = h g
  finite : ∀ h ∈ S, FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F) h))
  slice_mem : ∀ h ∈ S, slice B s h 1 ∈ leviSpan U
  smooth_U : ∀ i, ∀ v ∈ U i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ v
  smooth_V : ∀ i, ∀ v ∈ V i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ v
  mem_L : ∀ i, ∀ v ∈ U i, L i v ∈ V i
  translate_L : ∀ i, ∀ v ∈ U i, ∀ k ∈ unitaryCompact F (B.size i),
    L i (fun t => v (t * k)) = fun t => L i v (t * k)
  derivative_L : ∀ i, ∀ v ∈ U i, ∀ Y : Matrix (Fin (B.size i)) (Fin (B.size i)) F,
    L i (rightDerivative (matrixModel F (B.size i)) Y v) =
      rightDerivative (matrixModel F (B.size i)) Y (L i v)

variable {N : ℕ} {B : BlockShape N}

/-- The slice at `g` as a linear map of the function. -/
def sliceLinear (s : Fin B.length → ℂ) (g : Langlands.GeneralLinear N F) :
    (Langlands.GeneralLinear N F → ℂ) →ₗ[ℂ] (B.Levi F → ℂ) where
  toFun f := slice B s f g
  map_add' f₁ f₂ := by
    funext m
    simp [slice, mul_add]
  map_smul' c f := by
    funext m
    simp only [slice, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem sliceLinear_apply (s : Fin B.length → ℂ) (g : Langlands.GeneralLinear N F)
    (f : Langlands.GeneralLinear N F → ℂ) : sliceLinear s g f = slice B s f g :=
  rfl

theorem slice_eq_slice_rightTranslation (s : Fin B.length → ℂ)
    (f : Langlands.GeneralLinear N F → ℂ) (k : Langlands.GeneralLinear N F) :
    slice B s f k = slice B s (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k f) 1 := by
  funext m
  simp only [slice, mul_one]
  rfl

theorem slice_mul_right (s : Fin B.length → ℂ) (f : Langlands.GeneralLinear N F → ℂ)
    (g k : Langlands.GeneralLinear N F) :
    slice B s f (g * k) =
      slice B s (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k f) g := by
  funext m
  simp only [slice]
  rw [← mul_assoc]
  rfl

namespace TransferData

variable {s : Fin B.length → ℂ}
  {V : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
  (D : TransferData F B s V)
  (κ : CompactFactor F N)

/-- **The transfer** `Ψ(f)(x) = χ_s(m(x)) · (⊗_i L_i)(slice_{κ(x)} f)(m(x))`. -/
def transfer : (Langlands.GeneralLinear N F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear N F → ℂ) where
  toFun f x := inducingCharacter B s (κ.leviPart B x) *
    tensorOp D.L (slice B s f (κ.part x)) (κ.leviPart B x)
  map_add' f₁ f₂ := by
    funext x
    have h : slice B s (f₁ + f₂) (κ.part x) =
        slice B s f₁ (κ.part x) + slice B s f₂ (κ.part x) :=
      (sliceLinear s (κ.part x)).map_add f₁ f₂
    simp only [h, map_add, Pi.add_apply, mul_add]
  map_smul' c f := by
    funext x
    have h : slice B s (c • f) (κ.part x) = c • slice B s f (κ.part x) :=
      (sliceLinear s (κ.part x)).map_smul c f
    simp only [h, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem transfer_apply (f : Langlands.GeneralLinear N F → ℂ) (x : Langlands.GeneralLinear N F) :
    D.transfer κ f x = inducingCharacter B s (κ.leviPart B x) *
      tensorOp D.L (slice B s f (κ.part x)) (κ.leviPart B x) :=
  rfl

theorem slice_mem_of_mem_compact {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S)
    {k : Langlands.GeneralLinear N F} (hk : k ∈ unitaryCompact F N) :
    slice B s h k ∈ leviSpan D.U := by
  rw [slice_eq_slice_rightTranslation]
  exact D.slice_mem _ (D.translate h hh k hk)

/-- **Decomposition formula.** For `p ∈ P` and `k ∈ K`,
`Ψ(h)(p k) = χ_s(m_p) · (⊗_i L_i)(slice_k h)(m_p)`. -/
theorem transfer_mul {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S) (p : B.parabolic F)
    {k : Langlands.GeneralLinear N F} (hk : k ∈ unitaryCompact F N) :
    D.transfer κ h ((p : Langlands.GeneralLinear N F) * k) =
      inducingCharacter B s (B.leviProjection F p) *
        tensorOp D.L (slice B s h k) (B.leviProjection F p) := by
  obtain ⟨q, hq, hpart, hlevi⟩ := κ.exists_leviCompact_of_eq_mul B p hk rfl
  rw [transfer_apply, hpart, hlevi]
  have hslice : slice B s h (B.leviEmbedding F q * k) = fun m => slice B s h k (m * q) := by
    funext m
    simp only [slice, map_mul, mul_assoc, inducingCharacter_mul, inducingCharacter_eq_one s hq,
      mul_one]
  rw [hslice, tensorOp_translate q
    (fun i v hv => D.translate_L i v hv (q i) (mem_unitaryCompact_of_mem_leviCompact hq i))
    (D.slice_mem_of_mem_compact hh hk)]
  simp only [inv_mul_cancel_right, inducingCharacter_mul,
    inducingCharacter_eq_one s (inv_mem hq), mul_one]

theorem transfer_parabolic {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S)
    (p : B.parabolic F) :
    D.transfer κ h p = inducingCharacter B s (B.leviProjection F p) *
      tensorOp D.L (slice B s h 1) (B.leviProjection F p) := by
  have h1 := D.transfer_mul κ hh p (one_mem (unitaryCompact F N))
  rwa [mul_one] at h1

theorem transfer_leviEmbedding {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S)
    (m : B.Levi F) :
    D.transfer κ h (B.leviEmbedding F m) =
      inducingCharacter B s m * tensorOp D.L (slice B s h 1) m := by
  have h1 := D.transfer_parabolic κ hh (B.leviInParabolic F m)
  rwa [BlockShape.leviInParabolic_val, BlockShape.leviProjection_section] at h1

/-- `Ψ` commutes with right translation by `K`. -/
theorem transfer_rightTranslation {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S)
    {k : Langlands.GeneralLinear N F} (hk : k ∈ unitaryCompact F N) :
    D.transfer κ (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k h) =
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k (D.transfer κ h) := by
  funext x
  change _ = D.transfer κ h (x * k)
  have hx : x * k = (κ.parabolicPart B x : Langlands.GeneralLinear N F) * (κ.part x * k) := by
    rw [← mul_assoc, κ.parabolicPart_mul_part]
  rw [hx, D.transfer_mul κ hh _ (mul_mem (κ.part_mem x) hk), transfer_apply, slice_mul_right]
  rfl

/-- `Ψ(h)` is invariant under left translation by `U_P`. -/
theorem transfer_unipotent {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S)
    {u : Langlands.GeneralLinear N F} (hu : u ∈ B.unipotentSubgroup F)
    (x : Langlands.GeneralLinear N F) : D.transfer κ h (u * x) = D.transfer κ h x := by
  obtain ⟨u', hu', rfl⟩ := Subgroup.mem_map.mp hu
  have hx : (B.parabolic F).subtype u' * x =
      ((u' * κ.parabolicPart B x : B.parabolic F) : Langlands.GeneralLinear N F) * κ.part x := by
    rw [Subgroup.coe_mul, mul_assoc, κ.parabolicPart_mul_part]
    rfl
  have h1 : B.leviProjection F u' = 1 := MonoidHom.mem_ker.mp hu'
  rw [hx, D.transfer_mul κ hh _ (κ.part_mem x), map_mul, h1, one_mul, transfer_apply]
  rfl

/-- `Ψ(h)` is smooth. -/
theorem transfer_smooth {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (D.transfer κ h) := by
  let W := Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F) h)
  have : FiniteDimensional ℂ W := D.finite h hh
  have hWS : W ≤ D.S := Submodule.span_le.mpr (by
    rintro _ ⟨k, rfl⟩
    exact D.translate h hh k k.2)
  obtain ⟨t, e, he, hint⟩ := exists_interpolation W
  have hform : D.transfer κ h = fun x => ∑ y ∈ t, h (y * κ.part x) *
      (inducingCharacter B s (κ.leviPart B x) *
        tensorOp D.L (slice B s (e y) 1) (κ.leviPart B x)) := by
    funext x
    have hmem : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (κ.part x) h ∈ W :=
      Submodule.subset_span ⟨⟨κ.part x, κ.part_mem x⟩, rfl⟩
    have hsl : slice B s h (κ.part x) = ∑ y ∈ t, h (y * κ.part x) • slice B s (e y) 1 := by
      rw [slice_eq_slice_rightTranslation, ← sliceLinear_apply, hint _ hmem, map_sum]
      simp only [map_smul]
      rfl
    rw [transfer_apply, hsl, map_sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hform]
  refine contMDiff_finsetSum fun y _ => contMDiff_mul_fun (κ.contMDiff_comp_mul_part
    (D.smooth h hh) y) (contMDiff_mul_fun ?_ ?_)
  · refine κ.contMDiff_comp_leviPart_of_mem B (U := fun i => Submodule.span ℂ
      {detCharacter F (B.size i) (s i + (blockHalfExponent B.size i : ℂ))}) ?_ ?_
    · intro i v hv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
      exact contMDiff_const_mul_fun (contMDiff_detCharacter _ _) a
    · rw [inducingCharacter_eq_prodFun]
      exact prodFun_mem_leviSpan fun i => Submodule.mem_span_singleton_self _
  · exact κ.contMDiff_comp_leviPart_of_mem B (U := V) D.smooth_V
      (tensorOp_mem D.mem_L (D.slice_mem _ (hWS (he y))))

/-- The derivative identity along a skew-Hermitian direction at a Levi point. -/
theorem rightDerivative_transfer_compact {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S)
    {Y : Matrix (Fin N) (Fin N) F} (hY : Y ∈ skewAdjoint (Matrix (Fin N) (Fin N) F))
    (m : B.Levi F) :
    rightDerivative (matrixModel F N) Y (D.transfer κ h) (B.leviEmbedding F m) =
      D.transfer κ (rightDerivative (matrixModel F N) Y h) (B.leviEmbedding F m) := by
  let W := Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F) h)
  have : FiniteDimensional ℂ W := D.finite h hh
  let Λ : (Langlands.GeneralLinear N F → ℂ) →ₗ[ℂ] ℂ :=
    inducingCharacter B s m • ((LinearMap.proj m).comp ((tensorOp D.L).comp (sliceLinear s 1)))
  have hV : ∀ t : ℝ, (fun x => h (x * expCurve F Y t)) ∈ W := fun t =>
    Submodule.subset_span ⟨⟨expCurve F Y t, expCurve_mem_unitaryCompact hY t⟩, rfl⟩
  obtain ⟨-, hΛ⟩ := hasDerivAt_linear_translate (D.smooth h hh) (V := W) Y hV
  have h1 := hΛ Λ
  have h2 := hasDerivAt_mul_expCurve (D.transfer_smooth κ hh) (B.leviEmbedding F m) Y
  have hfun : (fun t => D.transfer κ h (B.leviEmbedding F m * expCurve F Y t)) =
      fun t => Λ (fun x => h (x * expCurve F Y t)) := by
    funext t
    have h3 := D.transfer_mul κ hh (B.leviInParabolic F m) (expCurve_mem_unitaryCompact hY t)
    rw [BlockShape.leviInParabolic_val, BlockShape.leviProjection_section] at h3
    rw [h3, slice_eq_slice_rightTranslation]
    rfl
  rw [hfun] at h2
  rw [h2.unique h1, D.transfer_leviEmbedding κ (D.derivative h hh Y) m]
  rfl

/-- The derivative identity along a block upper triangular direction at a Levi point. -/
theorem rightDerivative_transfer_parabolic {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S)
    {Z : Matrix (Fin N) (Fin N) F} (hZ : Z.BlockTriangular B.coordinateBlock) (m : B.Levi F) :
    rightDerivative (matrixModel F N) Z (D.transfer κ h) (B.leviEmbedding F m) =
      D.transfer κ (rightDerivative (matrixModel F N) Z h) (B.leviEmbedding F m) := by
  obtain ⟨c, hc⟩ := exists_hasDerivAt_inducingCharacter s hZ
  choose Dd hDd using fun i => exists_linear_rightDerivative (D.U i) (D.smooth_U i)
    (diagBlock B Z i)
  choose Dd' hDd' using fun i => exists_linear_rightDerivative (V i)
    (D.smooth_V i) (diagBlock B Z i)
  have hφ : slice B s h 1 ∈ leviSpan D.U := D.slice_mem h hh
  have hΦ : tensorOp D.L (slice B s h 1) ∈ leviSpan V :=
    tensorOp_mem D.mem_L hφ
  have hpar : ∀ (m' : B.Levi F) (t : ℝ), B.leviEmbedding F m' * expCurve F Z t =
      ((B.leviInParabolic F m' * ⟨expCurve F Z t, expCurve_mem_parabolic B hZ t⟩ :
        B.parabolic F) : Langlands.GeneralLinear N F) := by
    intro m' t
    rw [Subgroup.coe_mul, BlockShape.leviInParabolic_val]
  have hlev : ∀ (m' : B.Levi F) (t : ℝ), B.leviProjection F (B.leviInParabolic F m' *
      ⟨expCurve F Z t, expCurve_mem_parabolic B hZ t⟩) = m' * leviExpCurve B hZ t := by
    intro m' t
    rw [map_mul, BlockShape.leviProjection_section]
    rfl
  have hL := hasDerivAt_mul_expCurve (D.transfer_smooth κ hh) (B.leviEmbedding F m) Z
  have hL' : (fun t => D.transfer κ h (B.leviEmbedding F m * expCurve F Z t)) =
      fun t => inducingCharacter B s (m * leviExpCurve B hZ t) *
        tensorOp D.L (slice B s h 1) (m * leviExpCurve B hZ t) := by
    funext t
    rw [hpar, D.transfer_parabolic κ hh, hlev]
  rw [hL'] at hL
  rw [hL.unique (hasDerivAt_inducingCharacter_mul s D.smooth_V hZ hDd' hΦ m hc),
    D.transfer_leviEmbedding κ (D.derivative h hh Z) m]
  have hslice : slice B s (rightDerivative (matrixModel F N) Z h) 1 =
      c • slice B s h 1 + ∑ i, coordApply i (Dd i) (slice B s h 1) := by
    funext m'
    have hR := hasDerivAt_mul_expCurve (D.smooth h hh) (B.leviEmbedding F m') Z
    have hR' : (fun t => h (B.leviEmbedding F m' * expCurve F Z t)) =
        fun t => inducingCharacter B s (m' * leviExpCurve B hZ t) *
          slice B s h 1 (m' * leviExpCurve B hZ t) := by
      funext t
      rw [hpar, apply_parabolic_of_invariant (D.invariant h hh), hlev,
        apply_leviEmbedding_eq s h]
    rw [hR'] at hR
    have hu := hR.unique (hasDerivAt_inducingCharacter_mul s D.smooth_U hZ hDd hφ m' hc)
    simp only [slice, mul_one] at hu ⊢
    rw [hu, ← mul_assoc, inv_mul_cancel₀ (inducingCharacter_ne_zero s m'), one_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, slice, mul_one]
  have hcomm : ∀ i, tensorOp D.L (coordApply i (Dd i) (slice B s h 1)) =
      coordApply i (Dd' i) (tensorOp D.L (slice B s h 1)) := fun i =>
    tensorOp_coordApply i (fun v hv => by
      rw [hDd i v hv, D.derivative_L i v hv, hDd' i _ (D.mem_L i v hv)]) hφ
  rw [hslice, map_add, map_smul, map_sum]
  simp only [hcomm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]

/-- The derivative identity at a Levi point. -/
theorem rightDerivative_transfer_levi {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S)
    (Y : Matrix (Fin N) (Fin N) F) (m : B.Levi F) :
    rightDerivative (matrixModel F N) Y (D.transfer κ h) (B.leviEmbedding F m) =
      D.transfer κ (rightDerivative (matrixModel F N) Y h) (B.leviEmbedding F m) := by
  have hY : Y = (Y - compactPart B Y) + compactPart B Y := (sub_add_cancel _ _).symm
  rw [hY, rightDerivative_add_left, rightDerivative_add_left, map_add, Pi.add_apply,
    Pi.add_apply, D.rightDerivative_transfer_parabolic κ hh (blockTriangular_sub_compactPart B Y),
    D.rightDerivative_transfer_compact κ hh (compactPart_mem_skewAdjoint B Y)]

/-- **`Ψ` commutes with right derivatives.** -/
theorem transfer_rightDerivative {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S)
    (X : Matrix (Fin N) (Fin N) F) :
    rightDerivative (matrixModel F N) X (D.transfer κ h) =
      D.transfer κ (rightDerivative (matrixModel F N) X h) := by
  funext x
  obtain ⟨u, hu, hp⟩ := eq_unipotent_mul_leviEmbedding (κ.parabolicPart B x)
  have hx : x = u * (B.leviEmbedding F (B.leviProjection F (κ.parabolicPart B x)) *
      κ.part x) := by
    rw [← mul_assoc, ← hp, κ.parabolicPart_mul_part]
  have hk := κ.part_mem x
  rw [hx]
  generalize B.leviProjection F (κ.parabolicPart B x) = m
  generalize κ.part x = k at hk ⊢
  have hsm := D.transfer_smooth κ hh
  rw [rightDerivative_invariant hsm (fun g => D.transfer_unipotent κ hh hu g),
    D.transfer_unipotent κ (D.derivative h hh X) hu]
  have e1 : rightDerivative (matrixModel F N) X (D.transfer κ h) (B.leviEmbedding F m * k) =
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k
        (rightDerivative (matrixModel F N) X (D.transfer κ h)) (B.leviEmbedding F m) := rfl
  have e2 : D.transfer κ (rightDerivative (matrixModel F N) X h) (B.leviEmbedding F m * k) =
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k
        (D.transfer κ (rightDerivative (matrixModel F N) X h)) (B.leviEmbedding F m) := rfl
  rw [e1, e2, rightTranslation_rightDerivative hsm X k, ← D.transfer_rightTranslation κ hh hk,
    D.rightDerivative_transfer_levi κ (D.translate h hh k hk),
    ← rightTranslation_rightDerivative (D.smooth h hh) X k,
    D.transfer_rightTranslation κ (D.derivative h hh X) hk]

/-- The slice of `Ψ(h)` at `g` is `χ_s(m(g))` times the right translate by `m(g)` of
`(⊗_i L_i)(slice_{κ(g)} h)`. -/
theorem transfer_slice_eq {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S)
    (g : Langlands.GeneralLinear N F) : slice B s (D.transfer κ h) g =
      inducingCharacter B s (κ.leviPart B g) •
        fun m => tensorOp D.L (slice B s h (κ.part g)) (m * κ.leviPart B g) := by
  funext m
  have hx : B.leviEmbedding F m * g = ((B.leviInParabolic F m * κ.parabolicPart B g :
      B.parabolic F) : Langlands.GeneralLinear N F) * κ.part g := by
    rw [Subgroup.coe_mul, BlockShape.leviInParabolic_val, mul_assoc, κ.parabolicPart_mul_part]
  simp only [slice]
  rw [hx, D.transfer_mul κ hh _ (κ.part_mem g), map_mul, BlockShape.leviProjection_section,
    inducingCharacter_mul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (inducingCharacter_ne_zero s m), one_mul]
  rfl

/-- The slices of `Ψ(h)` lie in the span of products of functions from spaces `V'_i`
containing the `V_i` and stable under right translation. -/
theorem transfer_slice_mem_of
    {V' : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (hVV' : ∀ i, V i ≤ V' i)
    (hV' : ∀ i (t : Langlands.GeneralLinear (B.size i) F), ∀ v ∈ V' i, (fun x => v (x * t)) ∈ V' i)
    {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S)
    (g : Langlands.GeneralLinear N F) : slice B s (D.transfer κ h) g ∈ leviSpan V' := by
  rw [D.transfer_slice_eq κ hh g]
  refine Submodule.smul_mem _ _ (translate_mem_leviSpan (fun i v hv => hV' i _ v hv) ?_)
  exact leviSpan_mono hVV'
    (tensorOp_mem D.mem_L (D.slice_mem_of_mem_compact hh (κ.part_mem g)))

theorem iteratedRightDerivative_transfer {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S) :
    ∀ Xs : List (Matrix (Fin N) (Fin N) F),
      iteratedRightDerivative F Xs (D.transfer κ h) =
          D.transfer κ (iteratedRightDerivative F Xs h) ∧
        iteratedRightDerivative F Xs h ∈ D.S
  | [] => ⟨rfl, hh⟩
  | X :: Xs => by
    obtain ⟨h1, h2⟩ := iteratedRightDerivative_transfer hh Xs
    refine ⟨?_, D.derivative _ h2 X⟩
    change rightDerivative (matrixModel F N) X (iteratedRightDerivative F Xs (D.transfer κ h)) =
      D.transfer κ (rightDerivative (matrixModel F N) X (iteratedRightDerivative F Xs h))
    rw [h1, D.transfer_rightDerivative κ h2]

/-- The slice at `k ∈ K` of `Ψ(h)` is `(⊗_i L_i)(slice_k h)`. -/
theorem slice_transfer_of_mem {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S)
    {k : Langlands.GeneralLinear N F} (hk : k ∈ unitaryCompact F N) :
    slice B s (D.transfer κ h) k = tensorOp D.L (slice B s h k) := by
  funext m
  have h1 := D.transfer_mul κ hh (B.leviInParabolic F m) hk
  rw [BlockShape.leviInParabolic_val, BlockShape.leviProjection_section] at h1
  simp only [slice]
  rw [h1, ← mul_assoc, inv_mul_cancel₀ (inducingCharacter_ne_zero s m), one_mul]

/-- **Inverse transfers.** If `D₂` transfers back along maps `L'_i` with `L'_i (L_i v) = v` on
the `U_i`, and `Ψ(h)` lies in the source of `D₂`, then `Ψ'(Ψ(h)) = h`. -/
theorem transfer_transfer
    {V₂ : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (D₂ : TransferData F B s V₂) (hL : ∀ i, ∀ v ∈ D.U i, D₂.L i (D.L i v) = v)
    {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S) :
    D₂.transfer κ (D.transfer κ h) = h := by
  funext x
  rw [transfer_apply, D.slice_transfer_of_mem κ hh (κ.part_mem x),
    tensorOp_tensorOp_of_leftInverse hL (D.slice_mem_of_mem_compact hh (κ.part_mem x)),
    apply_eq_slice_part s κ (D.invariant h hh) x]

section Induced

variable {δ : Blocks F B} (D : TransferData F B s fun i => (δ i).KFinite)

/-- The slices of `Ψ(h)` lie in `π_1 ⊗ ⋯ ⊗ π_r` for `π = δ`. -/
theorem transfer_slice_mem {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S)
    (g : Langlands.GeneralLinear N F) : slice B s (D.transfer κ h) g ∈ leviProduct δ := by
  rw [leviProduct_eq_leviSpan]
  exact D.transfer_slice_mem_of κ (fun i => inf_le_left) (fun i t v hv => (δ i).translate t v hv)
    hh g

/-- **`Ψ` maps `S` into `I(δ, s)`.** -/
theorem transfer_mem_inducedSpace {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S) :
    D.transfer κ h ∈ inducedSpace δ s := by
  refine ⟨D.transfer_smooth κ hh, fun Xs => ?_⟩
  obtain ⟨h1, h2⟩ := D.iteratedRightDerivative_transfer κ hh Xs
  rw [h1]
  exact ⟨fun u hu g => D.transfer_unipotent κ h2 hu g, fun g => D.transfer_slice_mem κ h2 g⟩

/-- **`Ψ` maps `S` into the `K`-finite vectors of `I(δ, s)`.** -/
theorem transfer_mem_inducedKFinite {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S) :
    D.transfer κ h ∈ inducedKFinite δ s := by
  refine Submodule.mem_inf.mpr ⟨D.transfer_mem_inducedSpace κ hh, ?_⟩
  rw [mem_kFiniteVectors_iff]
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
        (k : Langlands.GeneralLinear N F) h)) := D.finite h hh
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ (Set.range
    fun k : unitaryCompact F N => Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
      (k : Langlands.GeneralLinear N F) h)).map (D.transfer κ)) ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨_, Submodule.subset_span ⟨k, rfl⟩, D.transfer_rightTranslation κ hh k.2⟩

end Induced

end TransferData

end LeviTensor

end Langlands.NormalizedIntertwining.Archimedean
