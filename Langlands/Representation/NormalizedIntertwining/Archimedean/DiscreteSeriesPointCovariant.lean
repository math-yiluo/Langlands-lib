import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransfer

/-!
# Smooth finite covariant functions

The smooth, right `K`-finite functions satisfying the slice covariance
conditions belong to the normalized induced module. Parabolic directions
differentiate the inducing character and the coefficient factors. Compact
directions differentiate within the finite span of compact translates.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π : Blocks F B}
  {s : Fin B.length → ℂ}

private abbrev rightTranslate (g : GeneralLinear N F) :=
  Whittaker.rightTranslation ℂ (GeneralLinear N F) g

private abbrev compactFinite :=
  kFiniteVectors (Whittaker.rightTranslation ℂ (GeneralLinear N F)) (unitaryCompact F N)

private theorem covariant_rightTranslate {f : GeneralLinear N F → ℂ}
    (hf : f ∈ covariantFunctions π s) (g : GeneralLinear N F) :
    rightTranslate g f ∈ covariantFunctions π s := by
  refine ⟨fun u hu x => ?_, fun x => ?_⟩
  · change f (u * x * g) = f (x * g)
    rw [mul_assoc, hf.1 u hu]
  · rw [← LeviTensor.slice_mul_right]
    exact hf.2 _

private def smoothCovariantFunctions (π : Blocks F B) (s : Fin B.length → ℂ) :
    Submodule ℂ (GeneralLinear N F → ℂ) where
  carrier := {f | ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f ∧ f ∈ covariantFunctions π s}
  zero_mem' := ⟨contMDiff_const, (covariantFunctions π s).zero_mem⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, (covariantFunctions π s).add_mem hf.2 hg.2⟩
  smul_mem' a _ hf := ⟨contMDiff_const_mul_fun hf.1 a, (covariantFunctions π s).smul_mem a hf.2⟩

private theorem smoothCovariant_rightTranslate {f : GeneralLinear N F → ℂ}
    (hf : f ∈ smoothCovariantFunctions π s) (g : GeneralLinear N F) :
    rightTranslate g f ∈ smoothCovariantFunctions π s :=
  ⟨hf.1.comp contMDiff_mul_right, covariant_rightTranslate hf.2 g⟩

private theorem slice_of_parabolic_mul {f : GeneralLinear N F → ℂ}
    (hf : ∀ u ∈ B.unipotentSubgroup F, ∀ g, f (u * g) = f g)
    (p : B.parabolic F) (k : GeneralLinear N F) :
    slice B s f (p.val * k) = inducingCharacter B s (B.leviProjection F p) •
      fun m => slice B s f k (m * B.leviProjection F p) := by
  funext m
  have h := apply_parabolic_of_invariant (f := rightTranslate k f)
    (fun u hu g => by
      change f (u * g * k) = f (g * k)
      rw [mul_assoc, hf u hu]) (B.leviInParabolic F m * p)
  rw [map_mul, BlockShape.leviProjection_section] at h
  have hm : f (B.leviEmbedding F m * (p.val * k)) =
      f (B.leviEmbedding F (m * B.leviProjection F p) * k) := by
    change f (((B.leviInParabolic F m).val * p.val) * k) =
      f (B.leviEmbedding F (m * B.leviProjection F p) * k) at h
    simpa only [BlockShape.leviInParabolic_val, mul_assoc] using h
  simp only [slice, Pi.smul_apply, smul_eq_mul, hm, inducingCharacter_mul]
  field_simp [inducingCharacter_ne_zero]

private theorem slice_rightDerivative_parabolic {f : GeneralLinear N F → ℂ}
    (hf : f ∈ smoothCovariantFunctions π s) {Z : Matrix (Fin N) (Fin N) F}
    (hZ : Z.BlockTriangular B.coordinateBlock) :
    slice B s (rightDerivative (matrixModel F N) Z f) 1 ∈ leviProduct π := by
  classical
  obtain ⟨c, hc⟩ := exists_hasDerivAt_inducingCharacter s hZ
  let U := fun i => (π i).space
  have hU : ∀ i, ∀ v ∈ U i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ v :=
    fun i => (π i).smooth
  choose D hD using fun i => exists_linear_rightDerivative (U i) (hU i) (diagBlock B Z i)
  let φ := slice B s f 1
  have hφ : φ ∈ leviSpan U := hf.2.2 1
  have hEq : slice B s (rightDerivative (matrixModel F N) Z f) 1 =
      c • φ + ∑ i, coordApply i (D i) φ := by
    funext m
    have h := hasDerivAt_mul_expCurve hf.1 (B.leviEmbedding F m) Z
    have hfun : (fun t => f (B.leviEmbedding F m * expCurve F Z t)) =
        fun t => inducingCharacter B s (m * leviExpCurve B hZ t) *
          φ (m * leviExpCurve B hZ t) := by
      funext t
      let p : B.parabolic F := B.leviInParabolic F m *
        ⟨expCurve F Z t, expCurve_mem_parabolic B hZ t⟩
      have hp : p.val = B.leviEmbedding F m * expCurve F Z t := by
        simp only [p, Subgroup.coe_mul, BlockShape.leviInParabolic_val]
      have he : B.leviProjection F p = m * leviExpCurve B hZ t := by
        dsimp only [p]
        rw [map_mul, BlockShape.leviProjection_section]
        rfl
      rw [← hp, apply_parabolic_of_invariant hf.2.1, he, apply_leviEmbedding_eq s f]
    rw [hfun] at h
    simp only [slice, mul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [h.unique (hasDerivAt_inducingCharacter_mul s hU hZ hD hφ m hc), ← mul_assoc,
      inv_mul_cancel₀ (inducingCharacter_ne_zero s m), one_mul]
  rw [hEq]
  apply Submodule.add_mem _ (Submodule.smul_mem _ c hφ)
  apply Submodule.sum_mem
  intro i _
  refine leviSpan_induction (p := fun ψ => coordApply i (D i) ψ ∈ leviSpan U)
    (fun w hw => ?_) (by simp) (fun ψ χ hψ hχ => by
      rw [map_add]
      exact Submodule.add_mem _ hψ hχ) (fun a ψ hψ => by
      rw [map_smul]
      exact Submodule.smul_mem _ a hψ) hφ
  rw [coordApply_prodFun]
  apply prodFun_mem_leviSpan
  intro j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self, hD i _ (hw i)]
    exact (π i).derivative (diagBlock B Z i) (w i) (hw i)
  · rw [Function.update_of_ne hj]
    exact hw j

private theorem slice_rightDerivative_compact {f : GeneralLinear N F → ℂ}
    (hf : f ∈ kFiniteFunctions (smoothCovariantFunctions π s) (unitaryCompact F N))
    {Y : Matrix (Fin N) (Fin N) F} (hY : Y ∈ skewAdjoint (Matrix (Fin N) (Fin N) F)) :
    slice B s (rightDerivative (matrixModel F N) Y f) 1 ∈ leviProduct π := by
  let W := Submodule.span ℂ (Set.range fun k : unitaryCompact F N => rightTranslate k.val f)
  have : FiniteDimensional ℂ W := (mem_kFiniteVectors_iff _ _ _).mp hf.2
  have hW : W ≤ smoothCovariantFunctions π s :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact smoothCovariant_rightTranslate hf.1 _)
  have ht (t : ℝ) : (fun x => f (x * expCurve F Y t)) ∈ W :=
    Submodule.subset_span ⟨⟨expCurve F Y t, expCurve_mem_unitaryCompact hY t⟩, rfl⟩
  have hd := (hasDerivAt_linear_translate hf.1.1 Y ht).1
  exact (hW hd).2.2 1

private theorem slice_rightDerivative_one {f : GeneralLinear N F → ℂ}
    (hf : f ∈ kFiniteFunctions (smoothCovariantFunctions π s) (unitaryCompact F N))
    (X : Matrix (Fin N) (Fin N) F) :
    slice B s (rightDerivative (matrixModel F N) X f) 1 ∈ leviProduct π := by
  let Y := compactPart B X
  let Z := X - Y
  have hZ := slice_rightDerivative_parabolic hf.1 (blockTriangular_sub_compactPart B X)
  have hY := slice_rightDerivative_compact hf (compactPart_mem_skewAdjoint B X)
  have h : rightDerivative (matrixModel F N) X f =
      rightDerivative (matrixModel F N) Z f + rightDerivative (matrixModel F N) Y f := by
    rw [← rightDerivative_add_left]
    simp [Z]
  rw [h, ← sliceLinear_apply, map_add]
  exact (leviProduct π).add_mem hZ hY

private theorem rightDerivative_mem_smoothCovariant (κ : CompactFactor F N)
    {f : GeneralLinear N F → ℂ}
    (hf : f ∈ kFiniteFunctions (smoothCovariantFunctions π s) (unitaryCompact F N))
    (X : Matrix (Fin N) (Fin N) F) :
    rightDerivative (matrixModel F N) X f ∈ smoothCovariantFunctions π s := by
  let D := rightDerivative (matrixModel F N) X f
  have hU : ∀ u ∈ B.unipotentSubgroup F, ∀ g, D (u * g) = D g :=
    fun u hu => rightDerivative_invariant hf.1.1 (hf.1.2.1 u hu) X
  refine ⟨contMDiff_iteratedRightDerivative hf.1.1 [X], hU, fun g => ?_⟩
  rw [← κ.parabolicPart_mul_part B g, slice_of_parabolic_mul hU, leviProduct_eq_leviSpan]
  apply Submodule.smul_mem
  apply translate_mem_leviSpan (fun i v hv => (π i).translate _ v hv)
  let k := κ.part g
  have hk := rightTranslation_mem_kFiniteFunctions (smoothCovariantFunctions π s)
    (unitaryCompact F N) (fun k _ f hf => smoothCovariant_rightTranslate hf k) hf (κ.part_mem g)
  have hslice := slice_rightDerivative_one hk (k.val * X * (k⁻¹ : GeneralLinear N F).val)
  have heq : slice B s (rightTranslate k D) 1 = slice B s D k := by
    rw [← LeviTensor.slice_mul_right, one_mul]
  change slice B s D k ∈ leviProduct π
  rw [← heq, rightTranslation_rightDerivative hf.1.1 X k]
  exact hslice

/-- Smooth, right `K`-finite functions satisfying the unipotent and Levi-slice
conditions belong to normalized induction. -/
def SmoothCovariantKFiniteInducedStatement : Prop :=
  ∀ (F : Type) [RCLike F] (N : ℕ) (_κ : CompactFactor F N)
    (B : BlockShape N) (π : Blocks F B) (s : Fin B.length → ℂ) (f : GeneralLinear N F → ℂ),
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f →
    f ∈ covariantFunctions π s → f ∈ compactFinite →
    f ∈ inducedKFinite π s

theorem smoothCovariantKFiniteInduced : SmoothCovariantKFiniteInducedStatement := by
  intro F _ N κ B π s f hsm hcov hfinite
  let V := smoothCovariantFunctions π s
  have hstep {g} (hg : g ∈ kFiniteFunctions V (unitaryCompact F N))
      (X : Matrix (Fin N) (Fin N) F) :
      rightDerivative (matrixModel F N) X g ∈ kFiniteFunctions V (unitaryCompact F N) :=
    ⟨rightDerivative_mem_smoothCovariant κ hg X,
      rightDerivative_mem_kFiniteVectors V (unitaryCompact F N) (fun _ hg => hg.1)
        (fun k _ g hg => smoothCovariant_rightTranslate hg k) hg X⟩
  have hiter (Xs : List (Matrix (Fin N) (Fin N) F)) :
      iteratedRightDerivative F Xs f ∈ kFiniteFunctions V (unitaryCompact F N) := by
    induction Xs with
    | nil => exact ⟨⟨hsm, hcov⟩, hfinite⟩
    | cons X Xs ih => exact hstep ih X
  exact ⟨⟨hsm, fun Xs => (hiter Xs).1.2⟩, hfinite⟩

end Langlands.NormalizedIntertwining.Archimedean
