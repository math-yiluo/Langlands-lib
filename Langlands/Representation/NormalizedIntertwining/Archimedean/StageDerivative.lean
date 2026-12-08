import Langlands.Representation.NormalizedIntertwining.Archimedean.StageSmooth

/-!
# Right derivatives of the induced map

For the induced map `stageMap C z L` of
`Langlands.Representation.NormalizedIntertwining.Archimedean.StageInduction`, this module proves
`R(X) (stageMap C z L f) = stageMap C z L (R(X) f)` for every real direction `X`, when `f` is
smooth and left invariant under the unipotent radical, its slices at unitary points lie in a
finite-dimensional space `W` of smooth functions on the block Levi with smooth images under `L`,
and `L` commutes on these slices with the derivatives `leviDeriv C E` of functions on the block
Levi along the diagonal blocks of a matrix `E`.
-/

open scoped Manifold ContDiff Matrix.Norms.Operator Topology NNReal

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.Stages

open Langlands.GeneralLinear Langlands.Archimedean
open Langlands.NormalizedIntertwining.Archimedean.LocalIwasawa

variable {F : Type} [RCLike F] {N : ℕ} (C : BlockShape N)

/-! ### Diagonal blocks and the extension to matrices -/

theorem diagBlock_leviEmbedding_mul (m : C.Levi F) (y : Matrix (Fin N) (Fin N) F)
    (i : Fin C.length) :
    diagBlock C i ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y) =
      ((m i : Langlands.GeneralLinear (C.size i) F) : Matrix (Fin (C.size i)) (Fin (C.size i)) F) *
        diagBlock C i y := by
  ext a b
  simp only [diagBlock, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← C.indexEquiv.sum_comp, Fintype.sum_sigma, Fintype.sum_eq_single i]
  · exact Finset.sum_congr rfl fun c _ => by
      rw [show C.indexEquiv ⟨i, c⟩ = C.index i c from rfl, C.leviEmbedding_apply_same F m i a c]
  · intro k hk
    exact Finset.sum_eq_zero fun c _ => by
      rw [show C.indexEquiv ⟨k, c⟩ = C.index k c from rfl,
        C.leviEmbedding_apply_ne F m a c (Ne.symm hk), zero_mul]

theorem leviEmbedding_mem_leviOpen (m : C.Levi F) :
    (C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) ∈ leviOpen C :=
  parabolic_mem_leviOpen C (C.leviInParabolic F m)

theorem one_mem_leviOpen : (1 : Matrix (Fin N) (Fin N) F) ∈ leviOpen C := by
  simpa using leviEmbedding_mem_leviOpen (F := F) C 1

theorem leviExtension_leviEmbedding (H : C.Levi F → ℂ) (m : C.Levi F) :
    leviExtension C H (C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) = H m := by
  have h := leviExtension_parabolic C H (C.leviInParabolic F m)
  rwa [C.leviInParabolic_val, C.leviProjection_section] at h

theorem leviExtension_one (H : C.Levi F → ℂ) : leviExtension C H 1 = H 1 := by
  simpa using leviExtension_leviEmbedding (F := F) C H 1

/-- Left multiplication by an embedded Levi element translates the function. -/
theorem leviExtension_leviEmbedding_mul (H : C.Levi F → ℂ) (m : C.Levi F)
    (y : Matrix (Fin N) (Fin N) F) :
    leviExtension C H ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y) =
      leviExtension C (fun m' => H (m * m')) y := by
  by_cases hy : y ∈ leviOpen C
  · have hmy : (C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y ∈ leviOpen C := fun i => by
      rw [diagBlock_leviEmbedding_mul]
      exact (Units.isUnit _).mul (hy i)
    rw [leviExtension_of_mem C H hmy, leviExtension_of_mem C _ hy]
    congr 1
    funext i
    apply Units.ext
    rw [IsUnit.unit_spec, diagBlock_leviEmbedding_mul, Pi.mul_apply, Units.val_mul,
      IsUnit.unit_spec]
  · have hmy : (C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y ∉ leviOpen C := by
      intro h
      apply hy
      intro i
      have h1 := h i
      rw [diagBlock_leviEmbedding_mul] at h1
      have h2 : diagBlock C i y =
          ((((m i)⁻¹ : Langlands.GeneralLinear (C.size i) F)) :
            Matrix (Fin (C.size i)) (Fin (C.size i)) F) *
          (((m i : Langlands.GeneralLinear (C.size i) F) :
            Matrix (Fin (C.size i)) (Fin (C.size i)) F) * diagBlock C i y) := by
        rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      rw [h2]
      exact (Units.isUnit _).mul h1
    have hy' : ¬ ∀ i, IsUnit (diagBlock C i y) := hy
    have hmy' : ¬ ∀ i, IsUnit (diagBlock C i
      ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y)) := hmy
    unfold leviExtension
    split_ifs
    rfl

theorem leviExtension_mul (H₁ H₂ : C.Levi F → ℂ) (y : Matrix (Fin N) (Fin N) F) :
    leviExtension C (fun m => H₁ m * H₂ m) y = leviExtension C H₁ y * leviExtension C H₂ y := by
  unfold leviExtension
  split_ifs <;> simp

theorem leviExtension_const_mul (c : ℂ) (H : C.Levi F → ℂ) (y : Matrix (Fin N) (Fin N) F) :
    leviExtension C (fun m => c * H m) y = c * leviExtension C H y := by
  unfold leviExtension
  split_ifs <;> simp

theorem leviExtension_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (H : ι → C.Levi F → ℂ)
    (y : Matrix (Fin N) (Fin N) F) :
    leviExtension C (fun m => ∑ a ∈ s, c a * H a m) y =
      ∑ a ∈ s, c a * leviExtension C (H a) y := by
  unfold leviExtension
  split_ifs <;> simp

theorem leviExtension_inducingCharacter_leviEmbedding_mul (z : Fin C.length → ℂ) (m : C.Levi F)
    (y : Matrix (Fin N) (Fin N) F) :
    leviExtension C (inducingCharacter C z) ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y) =
      inducingCharacter C z m * leviExtension C (inducingCharacter C z) y := by
  rw [leviExtension_leviEmbedding_mul]
  simp_rw [inducingCharacter_mul]
  exact leviExtension_const_mul C _ _ y

theorem inducingCharacter_one (z : Fin C.length → ℂ) : inducingCharacter (F := F) C z 1 = 1 :=
  inducingCharacter_of_compact C z 1 fun _ => one_mem _

theorem IsLeviSmooth.differentiableAt {H : C.Levi F → ℂ} (hH : IsLeviSmooth C H)
    {y : Matrix (Fin N) (Fin N) F} (hy : y ∈ leviOpen C) :
    DifferentiableAt ℝ (leviExtension C H) y :=
  (hH.differentiableOn (by simp)).differentiableAt ((isOpen_leviOpen C).mem_nhds hy)

theorem differentiableAt_leviExtension_leviEmbedding_mul {H : C.Levi F → ℂ}
    (hH : IsLeviSmooth C H) (m : C.Levi F) :
    DifferentiableAt ℝ
      (fun y => leviExtension C H ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y)) 1 := by
  have h : DifferentiableAt ℝ (leviExtension C H)
      ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * 1) := by
    rw [Matrix.mul_one]
    exact hH.differentiableAt C (leviEmbedding_mem_leviOpen C m)
  exact h.comp (f := fun y => (C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y) 1
    ((differentiableAt_const _).mul differentiableAt_id)

/-! ### Derivatives on the block Levi -/

/-- The derivative at `m` of a function `H` on the block Levi along a real matrix direction `E`,
`d/dt H(m exp(tE))|_{t=0}` computed through the extension of `H` to matrices: only the diagonal
blocks of `E` enter. -/
noncomputable def leviDeriv (E : Matrix (Fin N) (Fin N) F) (H : C.Levi F → ℂ) : C.Levi F → ℂ :=
  fun m => fderiv ℝ
    (fun y => leviExtension C H ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y)) 1 E

theorem leviDeriv_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) {H : ι → C.Levi F → ℂ}
    (hH : ∀ a ∈ s, IsLeviSmooth C (H a)) (E : Matrix (Fin N) (Fin N) F) :
    leviDeriv C E (fun m => ∑ a ∈ s, c a * H a m) =
      fun m => ∑ a ∈ s, c a * leviDeriv C E (H a) m := by
  funext m
  simp only [leviDeriv, leviExtension_sum]
  rw [fderiv_fun_sum fun a ha =>
    (differentiableAt_leviExtension_leviEmbedding_mul C (hH a ha) m).const_mul (c a)]
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [fderiv_const_mul (differentiableAt_leviExtension_leviEmbedding_mul C (hH a ha) m)]
  simp

/-- The product rule for `χ_{C,z} · H`: the derivative of the character at the identity
contributes the scalar `dχ(E) = d/dt χ_{C,z}(exp(tE))|_{t=0}`. -/
theorem leviDeriv_inducingCharacter_mul (z : Fin C.length → ℂ) (E : Matrix (Fin N) (Fin N) F)
    {H : C.Levi F → ℂ} (hH : IsLeviSmooth C H) (m : C.Levi F) :
    leviDeriv C E (fun m' => inducingCharacter C z m' * H m') m =
      inducingCharacter C z m *
        (fderiv ℝ (leviExtension C (inducingCharacter C z)) 1 E * H m + leviDeriv C E H m) := by
  have hχ := isLeviSmooth_inducingCharacter (F := F) C z
  have hfun : (fun y => leviExtension C (fun m' => inducingCharacter C z m' * H m')
      ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y)) =
      fun y => (inducingCharacter C z m * leviExtension C (inducingCharacter C z) y) *
        leviExtension C H ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y) := by
    funext y
    rw [leviExtension_mul, leviExtension_inducingCharacter_leviEmbedding_mul]
  have hd : DifferentiableAt ℝ (leviExtension C (inducingCharacter C z)) 1 :=
    hχ.differentiableAt C (one_mem_leviOpen C)
  have h1 : DifferentiableAt ℝ
      (fun y => inducingCharacter C z m * leviExtension C (inducingCharacter C z) y) 1 :=
    hd.const_mul _
  have h2 := differentiableAt_leviExtension_leviEmbedding_mul C hH m
  unfold leviDeriv
  rw [hfun, fderiv_fun_mul h1 h2, fderiv_const_mul hd]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Matrix.mul_one, leviExtension_one, inducingCharacter_one, leviExtension_leviEmbedding]
  ring

/-! ### The local factorization at the identity -/

theorem exists_parabolic_unitary_of_factor {p κ y : Matrix (Fin N) (Fin N) F} (hy : IsUnit y)
    (hpt : p.IsUpperTriangular) (hku : κ ∈ Matrix.unitaryGroup (Fin N) F) (hyeq : y = p * κ) :
    ∃ (q : C.parabolic F) (k : Langlands.GeneralLinear N F), k ∈ unitaryCompact F N ∧
      ((q : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) = p ∧
      (k : Matrix (Fin N) (Fin N) F) = κ := by
  have hd := (Matrix.isUnit_iff_isUnit_det y).mp hy
  rw [hyeq, Matrix.det_mul] at hd
  have hpu : IsUnit p :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hd)
  have hku' : IsUnit κ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hd)
  refine ⟨⟨hpu.unit, C.mem_parabolic_of_isUpperTriangular _ ?_⟩, hku'.unit, ?_,
    hpu.unit_spec, hku'.unit_spec⟩
  · rw [hpu.unit_spec]
    exact hpt
  · show ((hku'.unit : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) ∈
      Matrix.unitaryGroup (Fin N) F
    rw [hku'.unit_spec]
    exact hku

/-- A function left invariant under the unipotent radical is determined on `q k` by the slice
at `k`. -/
theorem apply_parabolic_mul_of_unipotent (z : Fin C.length → ℂ)
    {f : Langlands.GeneralLinear N F → ℂ}
    (hU : ∀ u ∈ C.unipotentSubgroup F, ∀ g, f (u * g) = f g) (q : C.parabolic F)
    (k : Langlands.GeneralLinear N F) :
    f ((q : Langlands.GeneralLinear N F) * k) =
      inducingCharacter C z (C.leviProjection F q) * slice C z f k (C.leviProjection F q) := by
  have hq : (q : Langlands.GeneralLinear N F) =
      (C.unipotentPart F q).1.val * C.leviEmbedding F (C.leviProjection F q) :=
    congrArg Subtype.val ((C.decomposition F).symm_apply_apply q).symm
  have hu : (C.unipotentPart F q).1.val ∈ C.unipotentSubgroup F :=
    ⟨(C.unipotentPart F q).1, (C.unipotentPart F q).2, rfl⟩
  rw [hq, mul_assoc, hU _ hu]
  simp only [slice]
  rw [← mul_assoc, mul_inv_cancel₀ (inducingCharacter_ne_zero z _), one_mul]

/-- The derivative at the identity of `y ↦ ∑_a c_a(y) H_a(m · p(y))` for a factor `p` with
`p(1) = 1` and derivative `upperPart` at `1`. -/
theorem fderiv_sum_mul_leviExtension {ι : Type*} [Fintype ι]
    {c : ι → Matrix (Fin N) (Fin N) F → ℂ} (hc : ∀ a, DifferentiableAt ℝ (c a) 1)
    {H : ι → C.Levi F → ℂ} (hH : ∀ a, IsLeviSmooth C (H a))
    {p : Matrix (Fin N) (Fin N) F → Matrix (Fin N) (Fin N) F} (hp1 : p 1 = 1)
    (hpd : HasFDerivAt p (upperPartCLM (F := F) (N := N)) 1) (m : C.Levi F)
    (Y : Matrix (Fin N) (Fin N) F) :
    fderiv ℝ (fun y => ∑ a, c a y *
        leviExtension C (H a) ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * p y)) 1 Y =
      ∑ a, (fderiv ℝ (c a) 1 Y * H a m + c a 1 * leviDeriv C (upperPart Y) (H a) m) := by
  have hg : ∀ a, HasFDerivAt
      (fun y => leviExtension C (H a) ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * p y))
      ((fderiv ℝ (fun y' => leviExtension C (H a)
        ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y')) 1).comp
          (upperPartCLM (F := F) (N := N))) 1 := by
    intro a
    have h := (differentiableAt_leviExtension_leviEmbedding_mul C (hH a) m).hasFDerivAt
    have h' : HasFDerivAt (fun y' => leviExtension C (H a)
        ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y'))
        (fderiv ℝ (fun y' => leviExtension C (H a)
          ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y')) 1) (p 1) := by
      rw [hp1]
      exact h
    exact h'.comp (1 : Matrix (Fin N) (Fin N) F) hpd
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => (hc a).hasFDerivAt.fun_mul (hg a)
  rw [hsum.fderiv, _root_.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, upperPartCLM_apply, hp1, Matrix.mul_one,
    leviExtension_leviEmbedding, leviDeriv]
  ring

/-! ### The derivative of the induced map -/

variable {C}

theorem IsSliceEquivariant.mul_right {z : Fin C.length → ℂ}
    {L : (C.Levi F → ℂ) →ₗ[ℂ] (C.Levi F → ℂ)} {f : Langlands.GeneralLinear N F → ℂ}
    (hf : IsSliceEquivariant C z L f) {k₀ : Langlands.GeneralLinear N F}
    (hk₀ : k₀ ∈ unitaryCompact F N) :
    IsSliceEquivariant C z L (fun x => f (x * k₀)) := by
  intro κ hκ k hk
  rw [← slice_mul_right C z f κ k₀]
  exact hf (κ * k₀) (mul_mem hκ hk₀) k hk

/-- **The derivative of the induced map at a parabolic point.** -/
theorem rightDerivative_stageMap_parabolic {z : Fin C.length → ℂ}
    {L : (C.Levi F → ℂ) →ₗ[ℂ] (C.Levi F → ℂ)} {f : Langlands.GeneralLinear N F → ℂ}
    (hfs : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hU : ∀ u ∈ C.unipotentSubgroup F, ∀ g, f (u * g) = f g)
    (hf : IsSliceEquivariant C z L f) (Y : Matrix (Fin N) (Fin N) F)
    (hfY : IsSliceEquivariant C z L (rightDerivative (matrixModel F N) Y f))
    (W : Submodule ℂ (C.Levi F → ℂ)) [FiniteDimensional ℂ W]
    (hW : ∀ κ ∈ unitaryCompact F N, slice C z f κ ∈ W)
    (hWs : ∀ w ∈ W, IsLeviSmooth C w) (hLs : ∀ w ∈ W, IsLeviSmooth C (L w))
    (he : L (leviDeriv C (upperPart Y) (slice C z f 1)) =
      leviDeriv C (upperPart Y) (L (slice C z f 1)))
    (q : C.parabolic F) :
    rightDerivative (matrixModel F N) Y (stageMap C z L f) q =
      stageMap C z L (rightDerivative (matrixModel F N) Y f) q := by
  classical
  obtain ⟨ι, _, x, u, hu, hexp⟩ := RealLeviProducts.exists_interp W
  obtain ⟨p, κ, -, hκ, hp1, hκ1, hpd, -, hev⟩ := exists_local_iwasawa_one (F := F) (N := N)
  -- the coordinates of the slice at `κ(y)`
  let c : ι → Matrix (Fin N) (Fin N) F → ℂ := fun a y =>
    (inducingCharacter C z (x a))⁻¹ *
      unitsExtension f ((C.leviEmbedding F (x a) : Matrix (Fin N) (Fin N) F) * κ y)
  have hc : ∀ a, DifferentiableAt ℝ (c a) 1 := by
    intro a
    have hunit : IsUnit ((C.leviEmbedding F (x a) : Matrix (Fin N) (Fin N) F) * κ 1) := by
      rw [hκ1, Matrix.mul_one]
      exact Units.isUnit _
    have hA : DifferentiableAt ℝ
        (fun y => (C.leviEmbedding F (x a) : Matrix (Fin N) (Fin N) F) * κ y) 1 :=
      (differentiableAt_const _).mul (hκ.differentiableAt (by simp))
    exact ((differentiableAt_unitsExtension hfs hunit).comp
      (f := fun y => (C.leviEmbedding F (x a) : Matrix (Fin N) (Fin N) F) * κ y) 1 hA).const_mul _
  have hc1 : ∀ a, c a 1 = slice C z f 1 (x a) := by
    intro a
    simp only [c, hκ1, unitsExtension_val, slice, mul_one]
  have hsl : ∀ (y : Matrix (Fin N) (Fin N) F) (k : Langlands.GeneralLinear N F),
      k ∈ unitaryCompact F N → (k : Matrix (Fin N) (Fin N) F) = κ y →
        slice C z f k = ∑ a, c a y • u a := by
    intro y k hk hk'
    refine (hexp _ (hW k hk)).trans (Finset.sum_congr rfl fun a _ => ?_)
    congr 1
    simp only [c, slice]
    rw [← hk', ← Units.val_mul, unitsExtension_val]
  have hfac : ∀ᶠ y in 𝓝 (1 : Matrix (Fin N) (Fin N) F), ∃ (q' : C.parabolic F)
      (k : Langlands.GeneralLinear N F), k ∈ unitaryCompact F N ∧
        ((q' : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) = p y ∧
        (k : Matrix (Fin N) (Fin N) F) = κ y ∧ y = p y * κ y := by
    filter_upwards [hev, isOpen_setOf_isUnit_matrix.mem_nhds
      (isUnit_one : IsUnit (1 : Matrix (Fin N) (Fin N) F))] with y hy hyu
    obtain ⟨q', k, hk, hq', hk'⟩ := exists_parabolic_unitary_of_factor C hyu hy.1 hy.2.1 hy.2.2
    exact ⟨q', k, hk, hq', hk', hy.2.2⟩
  have hmat : ∀ (m : C.Levi F) (q' : C.parabolic F) (y : Matrix (Fin N) (Fin N) F),
      ((q' : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) = p y →
      (((C.leviInParabolic F m * q' : C.parabolic F) : Langlands.GeneralLinear N F) :
        Matrix (Fin N) (Fin N) F) = (C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * p y := by
    intro m q' y hq'
    rw [Subgroup.coe_mul, Units.val_mul, C.leviInParabolic_val, hq']
  have hext : ∀ (H : C.Levi F → ℂ) (m : C.Levi F) (q' : C.parabolic F)
      (y : Matrix (Fin N) (Fin N) F),
      ((q' : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) = p y →
      leviExtension C H ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * p y) =
        H (m * C.leviProjection F q') := by
    intro H m q' y hq'
    rw [← hmat m q' y hq', leviExtension_parabolic, map_mul, C.leviProjection_section]
  -- the local formula for `f`
  have hR : ∀ m : C.Levi F, (fun y => unitsExtension f
      ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y)) =ᶠ[𝓝 1]
      fun y => ∑ a, c a y * leviExtension C (fun m' => inducingCharacter C z m' * u a m')
        ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * p y) := by
    intro m
    filter_upwards [hfac] with y hy
    obtain ⟨q', k, hk, hq', hk', hy⟩ := hy
    have hy' : (C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y =
        ((((C.leviInParabolic F m * q' : C.parabolic F) : Langlands.GeneralLinear N F) * k :
          Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) := by
      rw [Units.val_mul, hmat m q' y hq', hk', Matrix.mul_assoc, ← hy]
    rw [hy', unitsExtension_val, apply_parabolic_mul_of_unipotent C z hU, hsl y k hk hk',
      map_mul, C.leviProjection_section, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hext _ m q' y hq', Pi.smul_apply, smul_eq_mul]
    ring
  -- the local formula for the induced map
  have hLev : (fun y => unitsExtension (stageMap C z L f)
      (((q : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) * y)) =ᶠ[𝓝 1]
      fun y => ∑ a, c a y * leviExtension C (fun m' => inducingCharacter C z m' * L (u a) m')
        ((C.leviEmbedding F (C.leviProjection F q) : Matrix (Fin N) (Fin N) F) * p y) := by
    filter_upwards [hfac] with y hy
    obtain ⟨q', k, hk, hq', hk', hy⟩ := hy
    have hy' : ((q : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) * y =
        ((((q * q' : C.parabolic F) : Langlands.GeneralLinear N F) * k :
          Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) := by
      rw [Units.val_mul, Subgroup.coe_mul, Units.val_mul, hq', hk', Matrix.mul_assoc, ← hy]
    rw [hy', unitsExtension_val, stageMap_apply hf (q * q') hk, hsl y k hk hk', map_sum,
      map_mul, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hext _ _ q' y hq', map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hχs := isLeviSmooth_inducingCharacter (F := F) C z
  have hsm : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (stageMap C z L f) :=
    contMDiff_stageMap hf hfs W hW fun w hw => hχs.mul (hLs w hw)
  have hHL : ∀ a, IsLeviSmooth C (fun m' => inducingCharacter C z m' * L (u a) m') :=
    fun a => hχs.mul (hLs _ (hu a))
  have hHu : ∀ a, IsLeviSmooth C (fun m' => inducingCharacter C z m' * u a m') :=
    fun a => hχs.mul (hWs _ (hu a))
  have hw' : slice C z f 1 = ∑ a, c a 1 • u a := by
    refine (hexp _ (hW 1 (one_mem _))).trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [hc1]
  have hw : slice C z f 1 = fun m => ∑ a, c a 1 * u a m := by
    rw [hw']
    funext m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hLw : L (slice C z f 1) = fun m => ∑ a, c a 1 * L (u a) m := by
    rw [hw', map_sum]
    funext m
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hdw : leviDeriv C (upperPart Y) (slice C z f 1) =
      fun m => ∑ a, c a 1 * leviDeriv C (upperPart Y) (u a) m := by
    rw [hw]
    exact leviDeriv_sum C Finset.univ (fun a => c a 1) (H := u) (fun a _ => hWs _ (hu a)) _
  have hdLw : leviDeriv C (upperPart Y) (L (slice C z f 1)) =
      fun m => ∑ a, c a 1 * leviDeriv C (upperPart Y) (L (u a)) m := by
    rw [hLw]
    exact leviDeriv_sum C Finset.univ (fun a => c a 1) (H := fun a => L (u a))
      (fun a _ => hLs _ (hu a)) _
  -- the slice of `R(Y) f` at the identity
  have hRs : slice C z (rightDerivative (matrixModel F N) Y f) 1 =
      (∑ a, fderiv ℝ (c a) 1 Y • u a) +
        (fderiv ℝ (leviExtension C (inducingCharacter C z)) 1 (upperPart Y) • slice C z f 1 +
          leviDeriv C (upperPart Y) (slice C z f 1)) := by
    funext m
    have h1 : slice C z (rightDerivative (matrixModel F N) Y f) 1 m =
        (inducingCharacter C z m)⁻¹ *
          rightDerivative (matrixModel F N) Y f (C.leviEmbedding F m) := by
      simp only [slice, mul_one]
    rw [h1, rightDerivative_eq_fderiv_mul_left hfs, (hR m).fderiv_eq,
      fderiv_sum_mul_leviExtension C hc hHu hp1 hpd, hdw, hw]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [leviDeriv_inducingCharacter_mul C z _ (hWs _ (hu a))]
    have hne := inducingCharacter_ne_zero (F := F) z m
    field_simp
  rw [rightDerivative_eq_fderiv_mul_left hsm, hLev.fderiv_eq,
    fderiv_sum_mul_leviExtension C hc hHL hp1 hpd]
  conv_rhs => rw [← mul_one (q : Langlands.GeneralLinear N F)]
  rw [stageMap_apply hfY q (one_mem _), hRs, map_add, map_add, map_smul, he, hdLw, hLw, map_sum]
  simp only [map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [leviDeriv_inducingCharacter_mul C z _ (hLs _ (hu a))]
  ring

/-- **Right derivatives commute with the induced map.** For `f` smooth and left invariant under
the unipotent radical, with slices at unitary points in a finite-dimensional space `W` of
functions that are smooth on the block Levi together with their images under `L`, and with `L`
commuting with the Levi derivatives on these slices,
`R(X) (stageMap C z L f) = stageMap C z L (R(X) f)`. -/
theorem rightDerivative_stageMap {z : Fin C.length → ℂ}
    {L : (C.Levi F → ℂ) →ₗ[ℂ] (C.Levi F → ℂ)} {f : Langlands.GeneralLinear N F → ℂ}
    (hfs : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hU : ∀ u ∈ C.unipotentSubgroup F, ∀ g, f (u * g) = f g)
    (hf : IsSliceEquivariant C z L f) (X : Matrix (Fin N) (Fin N) F)
    (hfX : IsSliceEquivariant C z L (rightDerivative (matrixModel F N) X f))
    (W : Submodule ℂ (C.Levi F → ℂ)) [FiniteDimensional ℂ W]
    (hW : ∀ κ ∈ unitaryCompact F N, slice C z f κ ∈ W)
    (hWs : ∀ w ∈ W, IsLeviSmooth C w) (hLs : ∀ w ∈ W, IsLeviSmooth C (L w))
    (he : ∀ κ ∈ unitaryCompact F N, ∀ E : Matrix (Fin N) (Fin N) F,
      L (leviDeriv C E (slice C z f κ)) = leviDeriv C E (L (slice C z f κ))) :
    rightDerivative (matrixModel F N) X (stageMap C z L f) =
      stageMap C z L (rightDerivative (matrixModel F N) X f) := by
  funext g
  have hsm : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (stageMap C z L f) :=
    contMDiff_stageMap hf hfs W hW fun w hw =>
      (isLeviSmooth_inducingCharacter (F := F) C z).mul (hLs w hw)
  rw [iwasawa_eq C g]
  set q := iwasawaParabolic C g
  set k : Langlands.GeneralLinear N F := (iwasawaCompact C g : Langlands.GeneralLinear N F)
    with hk_def
  have hk : k ∈ unitaryCompact F N := (iwasawaCompact C g).2
  set Y : Matrix (Fin N) (Fin N) F := ((k : Langlands.GeneralLinear N F) :
    Matrix (Fin N) (Fin N) F) * X * (((k : Langlands.GeneralLinear N F)⁻¹ :
      Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) with hY
  have h1 : rightDerivative (matrixModel F N) X (stageMap C z L f)
      ((q : Langlands.GeneralLinear N F) * k) =
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k
        (rightDerivative (matrixModel F N) X (stageMap C z L f)) q := rfl
  have h2 : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k (stageMap C z L f) =
      stageMap C z L (fun x => f (x * k)) :=
    funext fun x => stageMap_mul_compact hf x hk
  have h3 : (fun x => rightDerivative (matrixModel F N) X f (x * k)) =
      rightDerivative (matrixModel F N) Y (fun x => f (x * k)) :=
    rightTranslation_rightDerivative hfs X k
  rw [h1, rightTranslation_rightDerivative hsm, h2, stageMap_mul_compact hfX _ hk, h3]
  have hfs' : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (fun x => f (x * k)) :=
    hfs.comp contMDiff_mul_right
  have hU' : ∀ u ∈ C.unipotentSubgroup F, ∀ g, f (u * g * k) = f (g * k) := by
    intro u hu g
    rw [mul_assoc]
    exact hU u hu _
  have hfY : IsSliceEquivariant C z L (rightDerivative (matrixModel F N) Y (fun x => f (x * k))) :=
    h3 ▸ hfX.mul_right hk
  have hW' : ∀ κ ∈ unitaryCompact F N, slice C z (fun x => f (x * k)) κ ∈ W := by
    intro κ hκ
    rw [← slice_mul_right]
    exact hW _ (mul_mem hκ hk)
  have he' : L (leviDeriv C (upperPart Y) (slice C z (fun x => f (x * k)) 1)) =
      leviDeriv C (upperPart Y) (L (slice C z (fun x => f (x * k)) 1)) := by
    rw [← slice_mul_right, one_mul]
    exact he k hk _
  exact rightDerivative_stageMap_parabolic hfs' hU' (hf.mul_right hk) Y hfY W hW' hWs hLs he' q

/-! ### Products of functions of the blocks -/

variable (C)

/-- `diagBlock C i` as a continuous real linear map. -/
noncomputable def diagBlockCLM (i : Fin C.length) :
    Matrix (Fin N) (Fin N) F →L[ℝ] Matrix (Fin (C.size i)) (Fin (C.size i)) F :=
  LinearMap.toContinuousLinearMap
    { toFun := diagBlock C i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem diagBlockCLM_apply (i : Fin C.length) (y : Matrix (Fin N) (Fin N) F) :
    diagBlockCLM C i y = diagBlock C i y := rfl

theorem diagBlock_one (i : Fin C.length) : diagBlock C i (1 : Matrix (Fin N) (Fin N) F) = 1 :=
  Matrix.submatrix_one _ (C.index i).injective

theorem leviExtension_add (H₁ H₂ : C.Levi F → ℂ) (y : Matrix (Fin N) (Fin N) F) :
    leviExtension C (H₁ + H₂) y = leviExtension C H₁ y + leviExtension C H₂ y := by
  unfold leviExtension
  split_ifs <;> simp

theorem leviExtension_prod_leviEmbedding_mul (v : ∀ i, Langlands.GeneralLinear (C.size i) F → ℂ)
    (m : C.Levi F) (y : Matrix (Fin N) (Fin N) F) :
    leviExtension C (fun m' => ∏ i, v i (m' i))
        ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y) =
      ∏ i, unitsExtension (v i)
        (((m i : Langlands.GeneralLinear (C.size i) F) :
          Matrix (Fin (C.size i)) (Fin (C.size i)) F) * diagBlock C i y) := by
  by_cases hy : y ∈ leviOpen C
  · have hmy : (C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y ∈ leviOpen C := fun i => by
      rw [diagBlock_leviEmbedding_mul]
      exact (Units.isUnit _).mul (hy i)
    rw [leviExtension_of_mem C _ hmy]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← diagBlock_leviEmbedding_mul]
    conv_rhs => rw [← (hmy i).unit_spec]
    rw [unitsExtension_val]
  · have hy' : ¬ ∀ i, IsUnit (diagBlock C i y) := hy
    simp only [not_forall] at hy'
    obtain ⟨i, hi⟩ := hy'
    have hmy : ¬ ∀ j, IsUnit (diagBlock C j
        ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y)) := fun h => by
      have h1 := h i
      rw [diagBlock_leviEmbedding_mul, Units.isUnit_units_mul] at h1
      exact hi h1
    have h0 : leviExtension C (fun m' => ∏ i, v i (m' i))
        ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y) = 0 := by
      unfold leviExtension
      split_ifs
      rfl
    rw [h0]
    refine (Finset.prod_eq_zero (Finset.mem_univ i) (unitsExtension_of_not_isUnit _ ?_)).symm
    rw [Units.isUnit_units_mul]
    exact hi

/-- **The Leibniz rule** on the block Levi: the derivative of `m ↦ ∏_i v_i(m_i)` along `E`
differentiates one factor `v_i` along the diagonal block `E_ii`. -/
theorem leviDeriv_prod {v : ∀ i, Langlands.GeneralLinear (C.size i) F → ℂ}
    (hv : ∀ i, ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ (v i))
    (E : Matrix (Fin N) (Fin N) F) :
    leviDeriv C E (fun m => ∏ i, v i (m i)) = fun m => ∑ i,
      (∏ j ∈ Finset.univ.erase i, v j (m j)) *
        rightDerivative (matrixModel F (C.size i)) (diagBlock C i E) (v i) (m i) := by
  classical
  funext m
  unfold leviDeriv
  simp_rw [leviExtension_prod_leviEmbedding_mul]
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin C.length)), HasFDerivAt
      (fun y : Matrix (Fin N) (Fin N) F => unitsExtension (v i)
        (((m i : Langlands.GeneralLinear (C.size i) F) :
          Matrix (Fin (C.size i)) (Fin (C.size i)) F) * diagBlock C i y))
      ((fderiv ℝ (fun y' => unitsExtension (v i)
        (((m i : Langlands.GeneralLinear (C.size i) F) :
          Matrix (Fin (C.size i)) (Fin (C.size i)) F) * y')) 1).comp (diagBlockCLM C i)) 1 := by
    intro i _
    have h := (differentiableAt_unitsExtension_mul_left (hv i) (m i)).hasFDerivAt
    have h' : HasFDerivAt (fun y' => unitsExtension (v i)
        (((m i : Langlands.GeneralLinear (C.size i) F) :
          Matrix (Fin (C.size i)) (Fin (C.size i)) F) * y'))
        (fderiv ℝ (fun y' => unitsExtension (v i)
          (((m i : Langlands.GeneralLinear (C.size i) F) :
            Matrix (Fin (C.size i)) (Fin (C.size i)) F) * y')) 1)
        (diagBlockCLM C i (1 : Matrix (Fin N) (Fin N) F)) := by
      rw [diagBlockCLM_apply, diagBlock_one]
      exact h
    exact h'.comp (1 : Matrix (Fin N) (Fin N) F)
      ((diagBlockCLM C i).hasFDerivAt (x := (1 : Matrix (Fin N) (Fin N) F)))
  rw [(HasFDerivAt.finsetProd hg).fderiv, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, diagBlockCLM_apply, diagBlock_one,
    Matrix.mul_one, unitsExtension_val, smul_eq_mul]
  rw [rightDerivative_eq_fderiv_mul_left (hv i)]

variable {C}

theorem leviDeriv_add {H₁ H₂ : C.Levi F → ℂ} (h₁ : IsLeviSmooth C H₁) (h₂ : IsLeviSmooth C H₂)
    (E : Matrix (Fin N) (Fin N) F) :
    leviDeriv C E (H₁ + H₂) = leviDeriv C E H₁ + leviDeriv C E H₂ := by
  funext m
  simp only [leviDeriv, leviExtension_add, Pi.add_apply]
  rw [fderiv_fun_add (differentiableAt_leviExtension_leviEmbedding_mul C h₁ m)
    (differentiableAt_leviExtension_leviEmbedding_mul C h₂ m)]
  rfl

theorem leviDeriv_smul {H : C.Levi F → ℂ} (h : IsLeviSmooth C H) (a : ℂ)
    (E : Matrix (Fin N) (Fin N) F) :
    leviDeriv C E (a • H) = a • leviDeriv C E H := by
  funext m
  have hfun : (fun y => leviExtension C (a • H)
      ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y)) =
      fun y => a * leviExtension C H ((C.leviEmbedding F m : Matrix (Fin N) (Fin N) F) * y) := by
    funext y
    exact leviExtension_const_mul C a H _
  simp only [leviDeriv, Pi.smul_apply, smul_eq_mul]
  rw [hfun, fderiv_const_mul (differentiableAt_leviExtension_leviEmbedding_mul C h m)]
  rfl

theorem leviDeriv_zero (E : Matrix (Fin N) (Fin N) F) :
    leviDeriv C E (0 : C.Levi F → ℂ) = 0 := by
  have h := leviDeriv_smul (isLeviSmooth_zero (C := C) (F := F)) 0 E
  simpa using h

open StageTensor in
theorem isLeviSmooth_of_mem_prodSpan
    {Z : ∀ i, Submodule ℂ (Langlands.GeneralLinear (C.size i) F → ℂ)}
    (hZ : ∀ i, ∀ v ∈ Z i, ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ v)
    {φ : C.Levi F → ℂ} (hφ : φ ∈ RealLeviProducts.prodSpan Z) : IsLeviSmooth C φ := by
  induction hφ using prodSpan_induction with
  | hprod v hv => exact isLeviSmooth_prod C v fun i => hZ i _ (hv i)
  | hzero => exact isLeviSmooth_zero
  | hadd φ ψ _ _ h₁ h₂ => exact h₁.add h₂
  | hsmul a φ _ h₁ => exact h₁.smul a

open StageTensor in
theorem isLeviSmooth_tensorMap
    {Z : ∀ i, Submodule ℂ (Langlands.GeneralLinear (C.size i) F → ℂ)}
    {T : ∀ i, (Langlands.GeneralLinear (C.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (C.size i) F → ℂ)}
    (hTZ : ∀ i, ∀ v ∈ Z i, ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ (T i v))
    {φ : C.Levi F → ℂ} (hφ : φ ∈ RealLeviProducts.prodSpan Z) :
    IsLeviSmooth C (tensorMap T φ) := by
  refine isLeviSmooth_of_mem_prodSpan (Z := fun i => (Z i).map (T i)) ?_
    (tensorMap_mem_prodSpan (fun i v hv => Submodule.mem_map_of_mem hv) hφ)
  rintro i _ ⟨w, hw, rfl⟩
  exact hTZ i w hw

theorem prod_update_eq {u : ∀ j : Fin C.length, Langlands.GeneralLinear (C.size j) F → ℂ}
    (i : Fin C.length) (w : Langlands.GeneralLinear (C.size i) F → ℂ) (m : C.Levi F) :
    (∏ j ∈ Finset.univ.erase i, u j (m j)) * w (m i) =
      ∏ j, Function.update u i w j (m j) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

open StageTensor in
/-- **`⊗_i T_i` commutes with the Levi derivatives** on the span of products of elements of
spaces `Z_i` of smooth functions, when every `T_i` commutes with the right derivatives on `Z_i`
and maps `Z_i` to smooth functions. -/
theorem tensorMap_leviDeriv
    {Z : ∀ i, Submodule ℂ (Langlands.GeneralLinear (C.size i) F → ℂ)}
    {T : ∀ i, (Langlands.GeneralLinear (C.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (C.size i) F → ℂ)}
    (hZ : ∀ i, ∀ v ∈ Z i, ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ v)
    (hTZ : ∀ i, ∀ v ∈ Z i, ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ (T i v))
    (hTR : ∀ i, ∀ v ∈ Z i, ∀ X, T i (rightDerivative (matrixModel F (C.size i)) X v) =
      rightDerivative (matrixModel F (C.size i)) X (T i v))
    {φ : C.Levi F → ℂ} (hφ : φ ∈ RealLeviProducts.prodSpan Z) (E : Matrix (Fin N) (Fin N) F) :
    tensorMap T (leviDeriv C E φ) = leviDeriv C E (tensorMap T φ) := by
  induction hφ using prodSpan_induction with
  | hprod v hv =>
    rw [leviDeriv_prod C (fun i => hZ i _ (hv i)), tensorMap_prod,
      leviDeriv_prod C (fun i => hTZ i _ (hv i))]
    simp_rw [prod_update_eq]
    have hsum : (fun m : C.Levi F => ∑ i, ∏ j, Function.update v i
        (rightDerivative (matrixModel F (C.size i)) (diagBlock C i E) (v i)) j (m j)) =
        ∑ i, fun m : C.Levi F => ∏ j, Function.update v i
          (rightDerivative (matrixModel F (C.size i)) (diagBlock C i E) (v i)) j (m j) := by
      funext m
      rw [Finset.sum_apply]
    rw [hsum, map_sum]
    simp_rw [tensorMap_prod]
    funext m
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst h
      simp only [Function.update_self]
      rw [hTR _ _ (hv _)]
    · simp only [Function.update_of_ne h]
  | hzero => simp [leviDeriv_zero]
  | hadd φ ψ hφ hψ h₁ h₂ =>
    rw [leviDeriv_add (isLeviSmooth_of_mem_prodSpan hZ hφ) (isLeviSmooth_of_mem_prodSpan hZ hψ),
      map_add, h₁, h₂, map_add, leviDeriv_add (isLeviSmooth_tensorMap hTZ hφ)
        (isLeviSmooth_tensorMap hTZ hψ)]
  | hsmul a φ hφ h₁ =>
    rw [leviDeriv_smul (isLeviSmooth_of_mem_prodSpan hZ hφ), map_smul, h₁, map_smul,
      leviDeriv_smul (isLeviSmooth_tensorMap hTZ hφ)]

open StageTensor in
/-- **Right derivatives commute with the induced map of `⊗_i T_i`.** -/
theorem rightDerivative_stageMap_tensorMap {z : Fin C.length → ℂ}
    {Z : ∀ i, Submodule ℂ (Langlands.GeneralLinear (C.size i) F → ℂ)}
    {T : ∀ i, (Langlands.GeneralLinear (C.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (C.size i) F → ℂ)}
    (hZ : ∀ i, ∀ v ∈ Z i, ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ v)
    (hTZ : ∀ i, ∀ v ∈ Z i, ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ (T i v))
    (hTR : ∀ i, ∀ v ∈ Z i, ∀ X, T i (rightDerivative (matrixModel F (C.size i)) X v) =
      rightDerivative (matrixModel F (C.size i)) X (T i v))
    {f : Langlands.GeneralLinear N F → ℂ}
    (hfs : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hU : ∀ u ∈ C.unipotentSubgroup F, ∀ g, f (u * g) = f g)
    (hf : IsSliceEquivariant C z (tensorMap T) f) (X : Matrix (Fin N) (Fin N) F)
    (hfX : IsSliceEquivariant C z (tensorMap T) (rightDerivative (matrixModel F N) X f))
    (W : Submodule ℂ (C.Levi F → ℂ)) [FiniteDimensional ℂ W]
    (hWZ : W ≤ RealLeviProducts.prodSpan Z)
    (hW : ∀ κ ∈ unitaryCompact F N, slice C z f κ ∈ W) :
    rightDerivative (matrixModel F N) X (stageMap C z (tensorMap T) f) =
      stageMap C z (tensorMap T) (rightDerivative (matrixModel F N) X f) :=
  rightDerivative_stageMap hfs hU hf X hfX W hW
    (fun _ hw => isLeviSmooth_of_mem_prodSpan hZ (hWZ hw))
    (fun _ hw => isLeviSmooth_tensorMap hTZ (hWZ hw))
    (fun κ hκ E => tensorMap_leviDeriv hZ hTZ hTR (hWZ (hW κ hκ)) E)

end Langlands.NormalizedIntertwining.Archimedean.Stages
