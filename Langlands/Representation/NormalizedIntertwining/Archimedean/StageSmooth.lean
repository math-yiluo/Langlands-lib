import Langlands.Representation.NormalizedIntertwining.Archimedean.StageInduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.LocalIwasawa
import Langlands.Representation.Archimedean.PrincipalSeriesStability
import Langlands.Representation.Archimedean.RealLeviProducts

/-!
# Induction in stages for archimedean block induction: smoothness

Smooth functions on a block Levi `M_C` are handled through their extension to the open set of
matrices whose diagonal blocks are invertible (`IsLeviSmooth`). The main theorem
`contMDiff_stageMap` states that the induced map `stageMap C z L f` of
`StageInduction.lean` is smooth when `f` is smooth, its slices at unitary points lie in a
finite-dimensional space `W`, and `m ↦ χ_{C,z}(m) L(w)(m)` is smooth on `M_C` for `w ∈ W`.
See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator Topology NNReal

-- As in `Langlands.Representation.Archimedean.GeneralLinear`: the charts on units need
-- reduction through the normed-ring instances of matrices.
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.Stages

open Langlands.GeneralLinear Langlands.Archimedean

variable {F : Type} [RCLike F] {N : ℕ} (C : BlockShape N)

/-! ### Matrix calculus -/

theorem contDiff_matrix_entry {n : ℕ} (p q : Fin n) :
    ContDiff ℝ ∞ (fun y : Matrix (Fin n) (Fin n) F => y p q) := by
  let L : Matrix (Fin n) (Fin n) F →ₗ[ℝ] F :=
    { toFun := fun y => y p q, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (LinearMap.toContinuousLinearMap L).contDiff

theorem contDiff_matrix_det {n : ℕ} :
    ContDiff ℝ ∞ (fun y : Matrix (Fin n) (Fin n) F => y.det) := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact ContDiff.sum fun σ _ =>
    contDiff_const.mul (contDiff_prod fun i _ => contDiff_matrix_entry (σ i) i)

theorem contDiffAt_ofReal_cpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ ∞ f y) (hpos : 0 < f y) (c : ℂ) :
    ContDiffAt ℝ ∞ (fun y => ((f y : ℝ) : ℂ) ^ c) y := by
  have hev : (fun y => ((f y : ℝ) : ℂ) ^ c) =ᶠ[𝓝 y]
      fun y => Complex.exp (((Real.log (f y) : ℝ) : ℂ) * c) := by
    filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hpos)] with z hz
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hz.ne'), ← Complex.ofReal_log hz.le]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp y (hf.log hpos.ne')).mul
    contDiffAt_const).cexp

/-- `y ↦ |det y|_F^c = (‖det y‖^{[F:ℝ]})^c` is smooth at invertible matrices. -/
theorem contDiffAt_detAbs_cpow {n : ℕ} {y : Matrix (Fin n) (Fin n) F} (hy : IsUnit y) (c : ℂ) :
    ContDiffAt ℝ ∞ (fun y : Matrix (Fin n) (Fin n) F =>
      (((‖y.det‖ ^ Module.finrank ℝ F : ℝ)) : ℂ) ^ c) y := by
  have hdet : y.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det y).mp hy).ne_zero
  have hf : ContDiffAt ℝ ∞ (fun y : Matrix (Fin n) (Fin n) F =>
      ‖y.det‖ ^ Module.finrank ℝ F) y :=
    ((contDiffAt_norm F hdet).comp y contDiff_matrix_det.contDiffAt).pow _
  exact contDiffAt_ofReal_cpow hf (pow_pos (norm_pos_iff.mpr hdet) _) c

/-- The character `g ↦ |det g|_F^c` of `GL_n(F)` is smooth. -/
theorem contMDiff_detAbs_cpow {n : ℕ} (c : ℂ) :
    ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ (fun g : Langlands.GeneralLinear n F =>
      ((((normalizedDeterminantAbs F n g : ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℂ) ^ c) := by
  refine contMDiff_of_contDiffOn (ψ := fun y : Matrix (Fin n) (Fin n) F =>
      (((‖y.det‖ ^ Module.finrank ℝ F : ℝ)) : ℂ) ^ c) ?_ fun g => ?_
  · exact fun y hy => (contDiffAt_detAbs_cpow hy c).contDiffWithinAt
  · rw [normalizedDeterminantAbs_apply]

/-! ### Smooth functions on the block Levi -/

/-- The diagonal block `i` of a matrix. -/
def diagBlock (i : Fin C.length) (y : Matrix (Fin N) (Fin N) F) :
    Matrix (Fin (C.size i)) (Fin (C.size i)) F :=
  y.submatrix (C.index i) (C.index i)

theorem contDiff_diagBlock (i : Fin C.length) : ContDiff ℝ ∞ (diagBlock (F := F) C i) := by
  let L : Matrix (Fin N) (Fin N) F →ₗ[ℝ] Matrix (Fin (C.size i)) (Fin (C.size i)) F :=
    { toFun := diagBlock C i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (LinearMap.toContinuousLinearMap L).contDiff

theorem diagBlock_parabolic (q : C.parabolic F) (i : Fin C.length) :
    diagBlock C i ((q : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) =
      (C.leviProjection F q i : Matrix (Fin (C.size i)) (Fin (C.size i)) F) := by
  ext a b
  rfl

/-- The open set of matrices whose diagonal blocks are invertible. -/
def leviOpen : Set (Matrix (Fin N) (Fin N) F) := {y | ∀ i, IsUnit (diagBlock C i y)}

theorem isOpen_leviOpen : IsOpen (leviOpen (F := F) C) := by
  have h : leviOpen (F := F) C = ⋂ i, diagBlock C i ⁻¹' {x | IsUnit x} := by
    ext y
    simp [leviOpen]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_setOf_isUnit_matrix.preimage (contDiff_diagBlock C i).continuous

theorem parabolic_mem_leviOpen (q : C.parabolic F) :
    ((q : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) ∈ leviOpen C := fun i => by
  rw [diagBlock_parabolic]
  exact Units.isUnit _

open Classical in
/-- A function on the block Levi, extended to matrices through the diagonal blocks (by `0` off
`leviOpen C`). -/
def leviExtension (H : C.Levi F → ℂ) (y : Matrix (Fin N) (Fin N) F) : ℂ :=
  if h : ∀ i, IsUnit (diagBlock C i y) then H fun i => (h i).unit else 0

theorem leviExtension_of_mem (H : C.Levi F → ℂ) {y : Matrix (Fin N) (Fin N) F}
    (hy : y ∈ leviOpen C) : leviExtension C H y = H fun i => (hy i).unit := by
  have hy' : ∀ i, IsUnit (diagBlock C i y) := hy
  unfold leviExtension
  split_ifs
  rfl

theorem leviExtension_parabolic (H : C.Levi F → ℂ) (q : C.parabolic F) :
    leviExtension C H ((q : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) =
      H (C.leviProjection F q) := by
  rw [leviExtension_of_mem C H (parabolic_mem_leviOpen C q)]
  congr 1
  funext i
  apply Units.ext
  rw [IsUnit.unit_spec, diagBlock_parabolic]

/-- A function on the block Levi is smooth when its extension to matrices is smooth on the open
set of matrices with invertible diagonal blocks. -/
def IsLeviSmooth (H : C.Levi F → ℂ) : Prop :=
  ContDiffOn ℝ ∞ (leviExtension C H) (leviOpen C)

variable {C}

theorem IsLeviSmooth.add {H₁ H₂ : C.Levi F → ℂ} (h₁ : IsLeviSmooth C H₁)
    (h₂ : IsLeviSmooth C H₂) : IsLeviSmooth C (H₁ + H₂) := by
  refine (ContDiffOn.add h₁ h₂).congr fun y hy => ?_
  simp only [leviExtension_of_mem C _ hy, Pi.add_apply]

theorem IsLeviSmooth.mul {H₁ H₂ : C.Levi F → ℂ} (h₁ : IsLeviSmooth C H₁)
    (h₂ : IsLeviSmooth C H₂) : IsLeviSmooth C (H₁ * H₂) := by
  refine (ContDiffOn.mul h₁ h₂).congr fun y hy => ?_
  simp only [leviExtension_of_mem C _ hy, Pi.mul_apply]

theorem IsLeviSmooth.smul {H : C.Levi F → ℂ} (h : IsLeviSmooth C H) (a : ℂ) :
    IsLeviSmooth C (a • H) := by
  refine (ContDiffOn.mul (contDiffOn_const (c := a)) h).congr fun y hy => ?_
  simp only [leviExtension_of_mem C _ hy, Pi.smul_apply, smul_eq_mul]

theorem isLeviSmooth_zero : IsLeviSmooth C (0 : C.Levi F → ℂ) := by
  refine (contDiffOn_const (c := (0 : ℂ))).congr fun y hy => ?_
  simp only [leviExtension_of_mem C _ hy, Pi.zero_apply]

variable (C)

/-- Products of smooth functions of the blocks are smooth on the block Levi. -/
theorem isLeviSmooth_prod (h : ∀ i : Fin C.length, Langlands.GeneralLinear (C.size i) F → ℂ)
    (hh : ∀ i, ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ (h i)) :
    IsLeviSmooth C (fun m => ∏ i, h i (m i)) := by
  have hc : ContDiffOn ℝ ∞ (fun y : Matrix (Fin N) (Fin N) F =>
      ∏ i, unitsExtension (h i) (diagBlock C i y)) (leviOpen C) :=
    contDiffOn_prod fun i _ => (contDiffOn_unitsExtension (hh i)).comp
      (contDiff_diagBlock C i).contDiffOn fun y hy => hy i
  refine hc.congr fun y hy => ?_
  rw [leviExtension_of_mem C _ hy]
  refine Finset.prod_congr rfl fun i _ => ?_
  conv_rhs => rw [← (hy i).unit_spec]
  rw [unitsExtension_val]

theorem isLeviSmooth_inducingCharacter (z : Fin C.length → ℂ) :
    IsLeviSmooth (F := F) C (inducingCharacter C z) :=
  isLeviSmooth_prod C (fun i g => ((((normalizedDeterminantAbs F (C.size i) g : ℝ≥0ˣ) : ℝ≥0) :
    ℝ) : ℂ) ^ (z i + (blockHalfExponent C.size i : ℂ))) fun _ => contMDiff_detAbs_cpow _

theorem isLeviSmooth_of_mem_leviProduct {π : Blocks F C} {H : C.Levi F → ℂ}
    (hH : H ∈ leviProduct π) : IsLeviSmooth C H := by
  induction hH using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨v, rfl⟩ := hφ
    exact isLeviSmooth_prod C _ fun i => (π i).smooth _ (v i).2
  | zero => exact isLeviSmooth_zero
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul a _ _ h => exact h.smul a

/-- `χ_{C,z} · H` is smooth for `H` in the tensor product `π_1 ⊗ ⋯ ⊗ π_c`. -/
theorem isLeviSmooth_inducingCharacter_mul {π : Blocks F C} (z : Fin C.length → ℂ)
    {H : C.Levi F → ℂ} (hH : H ∈ leviProduct π) :
    IsLeviSmooth C (fun m => inducingCharacter C z m * H m) :=
  (isLeviSmooth_inducingCharacter C z).mul (isLeviSmooth_of_mem_leviProduct C hH)

/-! ### Smoothness of the induced map -/

variable {C}

/-- **Smoothness of the induced map.** If `f` is smooth, its slices at unitary points lie in a
finite-dimensional space `W`, and `m ↦ χ_{C,z}(m) L(w)(m)` is smooth on the block Levi for every
`w ∈ W`, then `stageMap C z L f` is smooth. -/
theorem contMDiff_stageMap {z : Fin C.length → ℂ} {L : (C.Levi F → ℂ) →ₗ[ℂ] (C.Levi F → ℂ)}
    {f : Langlands.GeneralLinear N F → ℂ} (hf : IsSliceEquivariant C z L f)
    (hfs : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (W : Submodule ℂ (C.Levi F → ℂ)) [FiniteDimensional ℂ W]
    (hW : ∀ κ ∈ unitaryCompact F N, slice C z f κ ∈ W)
    (hL : ∀ w ∈ W, IsLeviSmooth C (fun m => inducingCharacter C z m * L w m)) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (stageMap C z L f) := by
  obtain ⟨ι, _, x, u, hu, hexp⟩ := RealLeviProducts.exists_interp W
  intro g₀
  obtain ⟨p, κ, hp, hκ, hev⟩ := exists_local_iwasawa (Units.isUnit g₀)
  let ψ : Matrix (Fin N) (Fin N) F → ℂ := fun y => ∑ k, ((inducingCharacter C z (x k))⁻¹ *
      unitsExtension f ((C.leviEmbedding F (x k) : Matrix (Fin N) (Fin N) F) * κ y)) *
      leviExtension C (fun m => inducingCharacter C z m * L (u k) m) (p y)
  -- the factorization `y = p(y) κ(y)` as a parabolic element times a unitary element
  have hfac : ∀ y : Matrix (Fin N) (Fin N) F, IsUnit y → (p y).IsUpperTriangular ∧
      κ y ∈ Matrix.unitaryGroup (Fin N) F ∧ y = p y * κ y →
      ∃ (q : C.parabolic F) (k : Langlands.GeneralLinear N F), k ∈ unitaryCompact F N ∧
        ((q : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) = p y ∧
        (k : Matrix (Fin N) (Fin N) F) = κ y := by
    rintro y hy ⟨hpt, hku, hyeq⟩
    have hd := (Matrix.isUnit_iff_isUnit_det y).mp hy
    rw [hyeq, Matrix.det_mul] at hd
    have hpu : IsUnit (p y) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hd)
    have hku' : IsUnit (κ y) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hd)
    refine ⟨⟨hpu.unit, C.mem_parabolic_of_isUpperTriangular _ ?_⟩, hku'.unit, ?_,
      hpu.unit_spec, hku'.unit_spec⟩
    · rw [hpu.unit_spec]
      exact hpt
    · show ((hku'.unit : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) ∈
        Matrix.unitaryGroup (Fin N) F
      rw [hku'.unit_spec]
      exact hku
  have hψ : ContDiffAt ℝ ∞ ψ (g₀ : Matrix (Fin N) (Fin N) F) := by
    obtain ⟨q₀, k₀, -, hq₀, hk₀⟩ := hfac _ (Units.isUnit g₀) hev.self_of_nhds
    have hp₀ : p g₀ ∈ leviOpen C := hq₀ ▸ parabolic_mem_leviOpen C q₀
    refine ContDiffAt.sum fun k _ => (contDiffAt_const.mul ?_).mul ?_
    · have hunit : IsUnit ((C.leviEmbedding F (x k) : Matrix (Fin N) (Fin N) F) * κ g₀) := by
        rw [← hk₀, ← Units.val_mul]
        exact Units.isUnit _
      have hA : ContDiffAt ℝ ∞ (fun y => (C.leviEmbedding F (x k) : Matrix (Fin N) (Fin N) F) *
          κ y) (g₀ : Matrix (Fin N) (Fin N) F) := contDiffAt_const.mul hκ
      exact ((contDiffOn_unitsExtension hfs).contDiffAt
        (isOpen_setOf_isUnit_matrix.mem_nhds hunit)).comp
          (f := fun y => (C.leviEmbedding F (x k) : Matrix (Fin N) (Fin N) F) * κ y) _ hA
    · exact ((hL _ (hu k)).contDiffAt ((isOpen_leviOpen C).mem_nhds hp₀)).comp _ hp
  have hev' : ∀ᶠ g : Langlands.GeneralLinear N F in 𝓝 g₀,
      (p (g : Matrix (Fin N) (Fin N) F)).IsUpperTriangular ∧
      κ (g : Matrix (Fin N) (Fin N) F) ∈ Matrix.unitaryGroup (Fin N) F ∧
      (g : Matrix (Fin N) (Fin N) F) = p g * κ g :=
    (Units.continuous_val.tendsto g₀).eventually hev
  have heq : (fun g : Langlands.GeneralLinear N F => ψ g) =ᶠ[𝓝 g₀] stageMap C z L f := by
    filter_upwards [hev'] with g hg
    obtain ⟨q, k, hk, hq, hk'⟩ := hfac _ (Units.isUnit g) hg
    have hgqk : g = (q : Langlands.GeneralLinear N F) * k := by
      apply Units.ext
      rw [Units.val_mul, hq, hk']
      exact hg.2.2
    have hsm : stageMap C z L f g = inducingCharacter C z (C.leviProjection F q) *
        L (slice C z f k) (C.leviProjection F q) := by
      rw [hgqk]
      exact stageMap_apply hf q hk
    rw [hsm, hexp _ (hW k hk), map_sum]
    simp only [ψ, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hq, leviExtension_parabolic, ← hk', ← Units.val_mul, unitsExtension_val]
    simp only [slice]
    ring
  exact ((hψ.contMDiffAt).comp g₀ Units.contMDiff_val.contMDiffAt).congr_of_eventuallyEq
    heq.symm

end Langlands.NormalizedIntertwining.Archimedean.Stages
