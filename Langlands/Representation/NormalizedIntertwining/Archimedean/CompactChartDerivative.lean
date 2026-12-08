import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointAnalytic
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransfer

/-! # Derivative stability from compact slices -/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}
  {π : Blocks F B} {s : Fin B.length → ℂ}

/-- Interpolating the finite compact orbit expresses the compact slices in terms of fixed
  Levi functions in any submodule containing the slices. -/
theorem exists_compact_slice_expansion
    {f : Langlands.GeneralLinear N F → ℂ} {V : Submodule ℂ (B.Levi F → ℂ)}
    (hK : f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F))
      (unitaryCompact F N))
    (hS : ∀ k : unitaryCompact F N, slice B s f k ∈ V) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → Langlands.GeneralLinear N F) (e : ι → B.Levi F → ℂ),
      (∀ i, e i ∈ V) ∧ ∀ k : unitaryCompact F N,
        slice B s f k = ∑ i, f (x i * k) • e i := by
  let W : Submodule ℂ (Langlands.GeneralLinear N F → ℂ) :=
    Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : _) f)
  have : FiniteDimensional ℂ W := (mem_kFiniteVectors_iff _ _ _).mp hK
  have hWV : W ≤ V.comap (sliceLinear s 1) := Submodule.span_le.mpr (by
    rintro _ ⟨k, rfl⟩
    change slice B s (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : _) f) 1 ∈ V
    rw [← slice_eq_slice_rightTranslation]
    exact hS k)
  obtain ⟨ι, hι, x, e, he, hexp⟩ := RealLeviProducts.exists_interp W
  refine ⟨ι, hι, x, fun i => slice B s (e i) 1, fun i => hWV (he i), fun k => ?_⟩
  have hk : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : _) f ∈ W :=
    Submodule.subset_span ⟨k, rfl⟩
  rw [slice_eq_slice_rightTranslation, hexp _ hk, slice_sum_smul]
  rfl

/-- Along a parabolic direction, differentiating the slice at the identity gives the
  character derivative and the derivatives in the diagonal blocks. -/
theorem slice_rightDerivative_parabolic_of_mem
    {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hI : ∀ u ∈ B.unipotentSubgroup F, ∀ g, f (u * g) = f g)
    {U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (hU : ∀ i, ∀ v ∈ U i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ v)
    (hS : slice B s f 1 ∈ leviSpan U)
    {Z : Matrix (Fin N) (Fin N) F} (hZ : Z.BlockTriangular B.coordinateBlock) {c : ℂ}
    (hc : HasDerivAt (fun z => inducingCharacter B s (leviExpCurve B hZ z)) c 0)
    {D : ∀ i : Fin B.length, (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (hD : ∀ i, ∀ v ∈ U i, D i v = rightDerivative (matrixModel F (B.size i)) (diagBlock B Z i) v) :
    slice B s (rightDerivative (matrixModel F N) Z f) 1 =
      c • slice B s f 1 + ∑ i, coordApply i (D i) (slice B s f 1) := by
  let φ := slice B s f 1
  funext m
  have h := hasDerivAt_mul_expCurve hf (B.leviEmbedding F m) Z
  have hcurve (z : ℝ) :
      f (B.leviEmbedding F m * expCurve F Z z) =
        inducingCharacter B s (m * leviExpCurve B hZ z) * φ (m * leviExpCurve B hZ z) := by
    let p : B.parabolic F := B.leviInParabolic F m * ⟨_, expCurve_mem_parabolic B hZ z⟩
    have hp : p.val = B.leviEmbedding F m * expCurve F Z z := rfl
    have hl : B.leviProjection F p = m * leviExpCurve B hZ z := by
      rw [show p = B.leviInParabolic F m * ⟨_, expCurve_mem_parabolic B hZ z⟩ from rfl,
        map_mul, BlockShape.leviProjection_section]
      rfl
    rw [← hp, apply_parabolic_of_invariant hI p, hl,
      apply_leviEmbedding_eq s f (m * leviExpCurve B hZ z)]
  have hh := hasDerivAt_inducingCharacter_mul s hU hZ hD hS m hc
  have hu := h.unique (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall hcurve))
  change (inducingCharacter B s m)⁻¹ *
      rightDerivative (matrixModel F N) Z f (B.leviEmbedding F m * 1) = _
  rw [mul_one, hu, ← mul_assoc, inv_mul_cancel₀ (inducingCharacter_ne_zero s m), one_mul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]

/-- Along a compact direction, differentiate the scalar coefficients of a finite expansion
  of the slices. -/
theorem slice_rightDerivative_compact_expansion
    {f : Langlands.GeneralLinear N F → ℂ} (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    {Y : Matrix (Fin N) (Fin N) F} (hY : Y ∈ skewAdjoint (Matrix (Fin N) (Fin N) F))
    {ι : Type} [Fintype ι] (x : ι → Langlands.GeneralLinear N F) (e : ι → B.Levi F → ℂ)
    (he : ∀ k : unitaryCompact F N, slice B s f k = ∑ i, f (x i * k) • e i) :
    slice B s (rightDerivative (matrixModel F N) Y f) 1 =
      ∑ i, rightDerivative (matrixModel F N) Y f (x i) • e i := by
  funext m
  have h := (hasDerivAt_mul_expCurve hf (B.leviEmbedding F m) Y).const_mul
    (inducingCharacter B s m)⁻¹
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    (hasDerivAt_mul_expCurve hf (x i) Y).mul_const (e i m)
  have heq (r : ℝ) :
      (inducingCharacter B s m)⁻¹ * f (B.leviEmbedding F m * expCurve F Y r) =
        ∑ i, f (x i * expCurve F Y r) * e i m := by
    simpa only [slice, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun (he ⟨expCurve F Y r, expCurve_mem_unitaryCompact hY r⟩) m
  simpa only [slice, mul_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    h.unique (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall heq))

private theorem coordApply_mem_leviSpan
    {U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (i : Fin B.length)
    {D : (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (hD : ∀ v ∈ U i, D v ∈ U i)
    {φ : B.Levi F → ℂ} (hφ : φ ∈ leviSpan U) :
    coordApply i D φ ∈ leviSpan U := by
  classical
  refine leviSpan_induction (p := fun ψ => coordApply i D ψ ∈ leviSpan U)
    (fun w hw => ?_) (by simp) (fun v w hv hw => ?_) (fun c v hv => ?_) hφ
  · rw [coordApply_prodFun]
    refine prodFun_mem_leviSpan fun j => ?_
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
      exact hD _ (hw i)
    · rw [Function.update_of_ne h]
      exact hw j
  · rw [map_add]
    exact (leviSpan U).add_mem hv hw
  · rw [map_smul]
    exact (leviSpan U).smul_mem c hv

private theorem slice_rightDerivative_mem_at_one
    {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hK : f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F))
      (unitaryCompact F N))
    (hI : ∀ u ∈ B.unipotentSubgroup F, ∀ g, f (u * g) = f g)
    (hS : ∀ k : unitaryCompact F N, slice B s f k ∈ leviProduct π)
    (X : Matrix (Fin N) (Fin N) F) :
    slice B s (rightDerivative (matrixModel F N) X f) 1 ∈ leviProduct π := by
  let Y := compactPart B X
  let Z := X - Y
  have hY : Y ∈ skewAdjoint (Matrix (Fin N) (Fin N) F) := compactPart_mem_skewAdjoint B X
  have hZ : Z.BlockTriangular B.coordinateBlock := blockTriangular_sub_compactPart B X
  obtain ⟨ι, _, x, e, he, hexp⟩ := exists_compact_slice_expansion hK hS
  have hC : slice B s (rightDerivative (matrixModel F N) Y f) 1 ∈ leviProduct π := by
    rw [slice_rightDerivative_compact_expansion hf hY x e hexp]
    exact Submodule.sum_mem _ fun i _ => (leviProduct π).smul_mem _ (he i)
  choose D hD using fun i =>
    exists_linear_rightDerivative (π i).space (π i).smooth (diagBlock B Z i)
  obtain ⟨c, hc⟩ := exists_hasDerivAt_inducingCharacter s hZ
  have h₁ : slice B s f 1 ∈ leviSpan (fun i => (π i).space) := hS 1
  have hP : slice B s (rightDerivative (matrixModel F N) Z f) 1 ∈ leviProduct π := by
    rw [slice_rightDerivative_parabolic_of_mem hf hI (fun i => (π i).smooth) h₁ hZ hc hD,
      leviProduct_eq_leviSpan]
    refine Submodule.add_mem _ (Submodule.smul_mem _ c h₁) (Submodule.sum_mem _ fun i _ => ?_)
    refine coordApply_mem_leviSpan i (fun v hv => ?_) h₁
    rw [hD i v hv]
    exact (π i).derivative (diagBlock B Z i) v hv
  have hX : Z + Y = X := sub_add_cancel X Y
  rw [← hX, rightDerivative_add_left, ← sliceLinear_apply, map_add]
  exact Submodule.add_mem _ hP hC

private theorem mem_covariantFunctions_of_compact_slices (κ : CompactFactor F N)
    {f : Langlands.GeneralLinear N F → ℂ}
    (hI : ∀ u ∈ B.unipotentSubgroup F, ∀ g, f (u * g) = f g)
    (hS : ∀ k : unitaryCompact F N, slice B s f k ∈ leviProduct π) :
    f ∈ covariantFunctions π s := by
  refine ⟨hI, fun g => ?_⟩
  let p := κ.parabolicPart B g
  let k : unitaryCompact F N := ⟨κ.part g, κ.part_mem g⟩
  let a := B.leviProjection F p
  let f' := Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : _) f
  have hI' (u : Langlands.GeneralLinear N F) (hu : u ∈ B.unipotentSubgroup F)
      (x : Langlands.GeneralLinear N F) : f' (u * x) = f' x := by
    change f (u * x * (k : Langlands.GeneralLinear N F)) = f (x * k)
    rw [mul_assoc, hI u hu]
  have hformula : slice B s f g = inducingCharacter B s a • fun m => slice B s f k (m * a) := by
    funext m
    let p' := B.leviInParabolic F m * p
    have hval : (p' : Langlands.GeneralLinear N F) * k = B.leviEmbedding F m * g := by
      rw [Subgroup.coe_mul, BlockShape.leviInParabolic_val, mul_assoc]
      exact congrArg (B.leviEmbedding F m * ·) (κ.parabolicPart_mul_part B g)
    have hproj : B.leviProjection F p' = m * a := by
      rw [map_mul, BlockShape.leviProjection_section]
    change (inducingCharacter B s m)⁻¹ * f (B.leviEmbedding F m * g) = _
    rw [← hval, show f ((p' : Langlands.GeneralLinear N F) * k) = f' p' from rfl,
      apply_parabolic_of_invariant hI', hproj, apply_leviEmbedding_eq s f', inducingCharacter_mul,
      ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (inducingCharacter_ne_zero s m), one_mul,
      ← slice_eq_slice_rightTranslation]
    rfl
  rw [hformula, leviProduct_eq_leviSpan]
  exact Submodule.smul_mem _ _ (translate_mem_leviSpan
    (fun i v hv => (π i).translate (a i) v hv) (hS k))

/-- A smooth compact-finite scalar function belongs to the compact-finite induced space
  when it is left unipotent invariant and its slices on the compact lie in the Levi product. -/
theorem mem_inducedKFinite_of_compact_slices (κ : CompactFactor F N)
    {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hK : f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F))
      (unitaryCompact F N))
    (hI : ∀ u ∈ B.unipotentSubgroup F, ∀ g, f (u * g) = f g)
    (hS : ∀ k : unitaryCompact F N, slice B s f k ∈ leviProduct π) :
    f ∈ inducedKFinite π s := by
  let V : Submodule ℂ (Langlands.GeneralLinear N F → ℂ) :=
    { carrier := {g | ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ g}
      zero_mem' := contMDiff_const
      add_mem' := fun hg hh => hg.add hh
      smul_mem' := fun c _ hg =>
        ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff.comp hg }
  have hV (g) (hg : g ∈ V) : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ g := hg
  have hVK (k : Langlands.GeneralLinear N F) (_ : k ∈ unitaryCompact F N) (g) (hg : g ∈ V) :
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k g ∈ V :=
    (hV g hg).comp contMDiff_mul_right
  have hD (Xs : List (Matrix (Fin N) (Fin N) F)) :
      let g := iteratedRightDerivative F Xs f
      g ∈ kFiniteFunctions V (unitaryCompact F N) ∧
        (∀ u ∈ B.unipotentSubgroup F, ∀ x, g (u * x) = g x) ∧
        ∀ k : unitaryCompact F N, slice B s g k ∈ leviProduct π := by
    induction Xs with
    | nil => exact ⟨⟨hf, hK⟩, hI, hS⟩
    | cons X Xs ih =>
      let g := iteratedRightDerivative F Xs f
      obtain ⟨hg, hIg, hSg⟩ := ih
      have hsm := hV g hg.1
      refine ⟨⟨contMDiff_rightDerivative hsm X,
        rightDerivative_mem_kFiniteVectors V _ hV hVK hg X⟩,
        fun u hu => rightDerivative_invariant hsm (hIg u hu) X, fun k => ?_⟩
      let g' := Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : _) g
      have hg' : g' ∈ kFiniteFunctions V (unitaryCompact F N) :=
        rightTranslation_mem_kFiniteFunctions V _ hVK hg k.2
      have hIg' (u : Langlands.GeneralLinear N F) (hu : u ∈ B.unipotentSubgroup F)
          (x : Langlands.GeneralLinear N F) : g' (u * x) = g' x := by
        change g (u * x * (k : Langlands.GeneralLinear N F)) = g (x * k)
        rw [mul_assoc]
        exact hIg u hu (x * k)
      have hSg' (q : unitaryCompact F N) : slice B s g' q ∈ leviProduct π := by
        rw [← slice_mul_right]
        exact hSg (q * k)
      change slice B s (rightDerivative (matrixModel F N) X g) k ∈ leviProduct π
      rw [slice_eq_slice_rightTranslation, rightTranslation_rightDerivative hsm]
      exact slice_rightDerivative_mem_at_one (hV g' hg'.1) hg'.2 hIg' hSg' _
  exact ⟨⟨hf, fun Xs => mem_covariantFunctions_of_compact_slices κ (hD Xs).2.1 (hD Xs).2.2⟩, hK⟩

end Langlands.NormalizedIntertwining.Archimedean
