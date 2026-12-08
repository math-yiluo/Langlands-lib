import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviPrincipalSeries
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactLeviSlice

/-! # Compact slices and transfer of archimedean block induction -/

noncomputable section

open Matrix
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean.BlockInductionExactness

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

local notation "G" => Langlands.GeneralLinear
local notation "K" => unitaryCompact
local notation:max "R" n:max => Whittaker.rightTranslation ℂ (G n F)
local notation:max "dR" n:max => rightDerivative (matrixModel F n)

abbrev Coefficients (F : Type) [RCLike F] {N : ℕ} (B : BlockShape N) :=
  ∀ i : Fin B.length, Submodule ℂ (G (B.size i) F → ℂ)

abbrev CoefficientOperators (F : Type) [RCLike F] {N : ℕ} (B : BlockShape N) :=
  ∀ i : Fin B.length, Module.End ℂ (G (B.size i) F → ℂ)

abbrev orbitSpan (f : G N F → ℂ) : Submodule ℂ (G N F → ℂ) :=
  Submodule.span ℂ (Set.range fun k : K F N => R N k.val f)

/-- The compact-slice conditions for a smooth scalar function on the ambient group. -/
structure CompactSections (s : Fin B.length → ℂ) (V : Coefficients F B) (f : G N F → ℂ) : Prop where
  smooth : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f
  invariant : ∀ u ∈ B.unipotentSubgroup F, ∀ g, f (u * g) = f g
  finite : f ∈ kFiniteVectors (R N) (K F N)
  slice_mem : ∀ k : K F N, slice B s f k.val ∈ leviSpan V

variable {s : Fin B.length → ℂ} {U V : Coefficients F B} {f : G N F → ℂ}

theorem CompactSections.finiteDimensional (hf : CompactSections s U f) :
    FiniteDimensional ℂ (orbitSpan f) :=
  (mem_kFiniteVectors_iff _ _ _).mp hf.finite

/-- Right translation by a compact element shifts the compact argument of the slice. -/
theorem CompactSections.rightTranslation (hf : CompactSections s U f) (k : K F N) :
    CompactSections s U (R N k.val f) := by
  refine ⟨hf.smooth.comp contMDiff_mul_right, fun u hu g => ?_, ?_, fun l => ?_⟩
  · change f (u * g * k.val) = f (g * k.val)
    rw [mul_assoc, hf.invariant u hu]
  · exact (rightTranslation_mem_kFiniteFunctions ⊤ (K F N) (fun _ _ _ _ => trivial)
      ⟨trivial, hf.finite⟩ k.2).2
  · rw [← slice_mul_right]
    exact hf.slice_mem (l * k)

private theorem slice_leviCompact (s : Fin B.length → ℂ) (f : G N F → ℂ)
    (k : G N F) {q : B.Levi F} (hq : q ∈ leviCompact F B) :
    slice B s f (B.leviEmbedding F q * k) = fun m => slice B s f k (m * q) := by
  funext m
  simp only [slice, map_mul, mul_assoc, inducingCharacter_mul, inducingCharacter_eq_one s hq,
    mul_one]

/-- The smooth compact factor extends a linear operation on the compact slices. -/
def compactTransfer (κ : CompactFactor F N) (s : Fin B.length → ℂ)
    (T : Module.End ℂ (B.Levi F → ℂ)) : Module.End ℂ (G N F → ℂ) :=
  LinearMap.pi fun x => inducingCharacter B s (κ.leviPart B x) •
    ((LinearMap.proj (κ.leviPart B x)).comp (T.comp (sliceLinear s (κ.part x))))

theorem compactTransfer_apply (κ : CompactFactor F N) (s : Fin B.length → ℂ)
    (T : Module.End ℂ (B.Levi F → ℂ)) (f : G N F → ℂ) (x : G N F) :
    compactTransfer κ s T f x = inducingCharacter B s (κ.leviPart B x) *
      T (slice B s f (κ.part x)) (κ.leviPart B x) := rfl

variable {T : Module.End ℂ (B.Levi F → ℂ)} (κ : CompactFactor F N)
  (hT : ∀ {q : B.Levi F}, q ∈ leviCompact F B → ∀ φ ∈ leviSpan U,
    T (fun m => φ (m * q)) = fun m => T φ (m * q))

include hT in
private theorem compactTransfer_mul (hf : CompactSections s U f)
    (p : B.parabolic F) (k : K F N) :
    compactTransfer κ s T f (p.val * k.val) = inducingCharacter B s (B.leviProjection F p) *
      T (slice B s f k.val) (B.leviProjection F p) := by
  obtain ⟨q, hq, hpart, hlevi⟩ := κ.exists_leviCompact_of_eq_mul B p k.2 rfl
  rw [compactTransfer_apply, hpart, hlevi, slice_leviCompact s f k.val hq,
    hT hq _ (hf.slice_mem k)]
  simp only [inv_mul_cancel_right, inducingCharacter_mul,
    inducingCharacter_eq_one s (inv_mem hq), mul_one]

include hT in
theorem slice_compactTransfer (hf : CompactSections s U f) (k : K F N) :
    slice B s (compactTransfer κ s T f) k.val = T (slice B s f k.val) := by
  funext m
  have h := compactTransfer_mul κ hT hf (B.leviInParabolic F m) k
  rw [BlockShape.leviInParabolic_val, BlockShape.leviProjection_section] at h
  simp only [slice]
  rw [h, ← mul_assoc, inv_mul_cancel₀ (inducingCharacter_ne_zero s m), one_mul]

include hT in
theorem compactTransfer_rightTranslation (hf : CompactSections s U f) (k : K F N) :
    compactTransfer κ s T (R N k.val f) = R N k.val (compactTransfer κ s T f) := by
  funext x
  change _ = compactTransfer κ s T f (x * k.val)
  have hx : x * k.val = (κ.parabolicPart B x).val * (⟨κ.part x, κ.part_mem x⟩ * k : K F N).val := by
    rw [Subgroup.coe_mul, ← mul_assoc, κ.parabolicPart_mul_part]
  rw [hx, compactTransfer_mul κ hT hf, compactTransfer_apply,
    ← slice_mul_right s f (κ.part x) k.val]
  rfl

include hT in
private theorem compactTransfer_invariant (hf : CompactSections s U f)
    (u : G N F) (hu : u ∈ B.unipotentSubgroup F) (x : G N F) :
    compactTransfer κ s T f (u * x) = compactTransfer κ s T f x := by
  obtain ⟨u', hu', rfl⟩ := Subgroup.mem_map.mp hu
  have hx : u'.val * x = (u' * κ.parabolicPart B x).val * κ.part x := by
    rw [Subgroup.coe_mul, mul_assoc, κ.parabolicPart_mul_part]
  have hlev : B.leviProjection F u' = 1 := MonoidHom.mem_ker.mp hu'
  change compactTransfer κ s T f (u'.val * x) = _
  rw [hx, compactTransfer_mul κ hT hf _ ⟨κ.part x, κ.part_mem x⟩, map_mul, hlev, one_mul,
    compactTransfer_apply]
  rfl

private theorem compactTransfer_smooth (hf : CompactSections s U f)
    (hV : ∀ i, ∀ v ∈ V i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ v)
    (hTV : ∀ φ ∈ leviSpan U, T φ ∈ leviSpan V) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (compactTransfer κ s T f) := by
  have : FiniteDimensional ℂ (orbitSpan f) := hf.finiteDimensional
  obtain ⟨t, e, he, hint⟩ := exists_interpolation (orbitSpan f)
  have hform : compactTransfer κ s T f = fun x => ∑ y ∈ t, f (y * κ.part x) *
      (inducingCharacter B s (κ.leviPart B x) * T (slice B s (e y) 1) (κ.leviPart B x)) := by
    funext x
    have hmem : R N (κ.part x) f ∈ orbitSpan f :=
      Submodule.subset_span ⟨⟨κ.part x, κ.part_mem x⟩, rfl⟩
    have hsl : slice B s f (κ.part x) = ∑ y ∈ t, f (y * κ.part x) • slice B s (e y) 1 := by
      rw [slice_eq_slice_rightTranslation, ← sliceLinear_apply, hint _ hmem, map_sum]
      simp only [map_smul]
      rfl
    rw [compactTransfer_apply, hsl, map_sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hslice : orbitSpan f ≤ (leviSpan U).comap (sliceLinear s 1) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact (hf.rightTranslation k).slice_mem 1
  rw [hform]
  refine contMDiff_finsetSum fun y _ => contMDiff_mul_fun (κ.contMDiff_comp_mul_part
    hf.smooth y) (contMDiff_mul_fun ?_ ?_)
  · refine κ.contMDiff_comp_leviPart_of_mem B (U := fun i => Submodule.span ℂ
      {detCharacter F (B.size i) (s i + (blockHalfExponent B.size i : ℂ))}) ?_ ?_
    · intro i v hv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
      exact contMDiff_const_mul_fun (contMDiff_detCharacter _ _) a
    · rw [inducingCharacter_eq_prodFun]
      exact prodFun_mem_leviSpan fun i => Submodule.mem_span_singleton_self _
  · exact κ.contMDiff_comp_leviPart_of_mem B hV (hTV _ (hslice (he y)))

include hT in
/-- Applying the compact coefficient map preserves all compact-slice conditions. -/
theorem compactTransfer_conditions (hf : CompactSections s U f)
    (hV : ∀ i, ∀ v ∈ V i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ v)
    (hTV : ∀ φ ∈ leviSpan U, T φ ∈ leviSpan V) :
    CompactSections s V (compactTransfer κ s T f) := by
  refine ⟨compactTransfer_smooth κ hf hV hTV, compactTransfer_invariant κ hT hf, ?_, ?_⟩
  · rw [mem_kFiniteVectors_iff]
    have : FiniteDimensional ℂ (orbitSpan f) := hf.finiteDimensional
    apply Submodule.finiteDimensional_of_le (S₂ := (orbitSpan f).map (compactTransfer κ s T))
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨k, rfl⟩, compactTransfer_rightTranslation κ hT hf k⟩
  · intro k
    rw [slice_compactTransfer κ hT hf k]
    exact hTV _ (hf.slice_mem k)

section Derivatives

variable (hU : ∀ i, ∀ v ∈ U i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ v)

include hU in
/-- The derivative of the slice at the identity in a parabolic direction is the sum of the
character derivative and the derivatives on the individual Levi factors. -/
theorem slice_rightDerivative_parabolic (hf : CompactSections s U f)
    {Z : Matrix (Fin N) (Fin N) F} (hZ : Z.BlockTriangular B.coordinateBlock)
    {D : CoefficientOperators F B} (hD : ∀ i, ∀ v ∈ U i, D i v = dR (B.size i) (diagBlock B Z i) v)
    {c : ℂ} (hc : HasDerivAt (fun t => inducingCharacter B s (leviExpCurve B hZ t)) c 0) :
    slice B s (dR N Z f) 1 = c • slice B s f 1 + ∑ i, coordApply i (D i) (slice B s f 1) := by
  have hφ : slice B s f 1 ∈ leviSpan U := hf.slice_mem (1 : K F N)
  funext m
  have h := hasDerivAt_mul_expCurve hf.smooth (B.leviEmbedding F m) Z
  have hcurve : (fun t => f (B.leviEmbedding F m * expCurve F Z t)) =
      fun t => inducingCharacter B s (m * leviExpCurve B hZ t) *
        slice B s f 1 (m * leviExpCurve B hZ t) := by
    funext t
    let p : B.parabolic F := B.leviInParabolic F m * ⟨_, expCurve_mem_parabolic B hZ t⟩
    have hp : p.val = B.leviEmbedding F m * expCurve F Z t := rfl
    have hm : B.leviProjection F p = m * leviExpCurve B hZ t := by
      rw [show p = B.leviInParabolic F m * ⟨_, expCurve_mem_parabolic B hZ t⟩ from rfl,
        map_mul, BlockShape.leviProjection_section]
      rfl
    rw [← hp, apply_parabolic_of_invariant hf.invariant p, hm, apply_leviEmbedding_eq s f]
  rw [hcurve] at h
  have hval := h.unique (hasDerivAt_inducingCharacter_mul s hU hZ hD hφ m hc)
  simp only [slice, mul_one] at hval ⊢
  rw [hval, ← mul_assoc, inv_mul_cancel₀ (inducingCharacter_ne_zero s m), one_mul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, slice, mul_one]

private theorem CompactSections.compactDerivative (hf : CompactSections s U f)
    {Y : Matrix (Fin N) (Fin N) F} (hY : Y ∈ skewAdjoint (Matrix (Fin N) (Fin N) F)) :
    dR N Y f ∈ orbitSpan f ∧
      ∀ Λ : (G N F → ℂ) →ₗ[ℂ] ℂ,
        HasDerivAt (fun t => Λ (R N (expCurve F Y t) f)) (Λ (dR N Y f)) 0 := by
  have : FiniteDimensional ℂ (orbitSpan f) := hf.finiteDimensional
  exact hasDerivAt_linear_translate hf.smooth Y fun t =>
    Submodule.subset_span ⟨⟨expCurve F Y t, expCurve_mem_unitaryCompact hY t⟩, rfl⟩

private theorem coordApply_mem {i : Fin B.length} {D : Module.End ℂ (G (B.size i) F → ℂ)}
    (hD : ∀ v ∈ U i, D v ∈ U i) {φ : B.Levi F → ℂ} (hφ : φ ∈ leviSpan U) :
    coordApply i D φ ∈ leviSpan U := by
  refine leviSpan_induction (p := fun ψ => coordApply i D ψ ∈ leviSpan U)
    (fun w hw => ?_) (by simp) (fun ψ χ hψ hχ => ?_) (fun a ψ hψ => ?_) hφ
  · rw [coordApply_prodFun]
    apply prodFun_mem_leviSpan
    intro l
    by_cases h : l = i
    · subst l
      simpa only [Function.update_self] using hD _ (hw i)
    · simpa only [Function.update_of_ne h] using hw l
  · simpa only [map_add] using (leviSpan U).add_mem hψ hχ
  · simpa only [map_smul] using (leviSpan U).smul_mem a hψ

private def smoothScalarFunctions (F : Type) [RCLike F] (n : ℕ) :
    Submodule ℂ (G n F → ℂ) where
  carrier := {f | ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f}
  zero_mem' := contMDiff_const
  add_mem' hf hg := hf.add hg
  smul_mem' a _ hf := ((a • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff.comp hf

/-- Coefficientwise stability under right derivatives in real tangent directions. -/
def DerivativeStable (U : Coefficients F B) : Prop :=
  ∀ (i : Fin B.length) (X : Matrix (Fin (B.size i)) (Fin (B.size i)) F)
    (v : G (B.size i) F → ℂ), v ∈ U i →
      rightDerivative (matrixModel F (B.size i)) X v ∈ U i

variable (hUd : DerivativeStable U)

include hU hUd in
private theorem CompactSections.slice_rightDerivative_one (hf : CompactSections s U f)
    (X : Matrix (Fin N) (Fin N) F) : slice B s (dR N X f) 1 ∈ leviSpan U := by
  let Z := X - compactPart B X
  let Y := compactPart B X
  have hX : X = Z + Y := (sub_add_cancel _ _).symm
  have hZ : Z.BlockTriangular B.coordinateBlock := blockTriangular_sub_compactPart B X
  obtain ⟨c, hc⟩ := exists_hasDerivAt_inducingCharacter s hZ
  choose D hD using fun i => exists_linear_rightDerivative (U i) (hU i) (diagBlock B Z i)
  have hZmem : slice B s (dR N Z f) 1 ∈ leviSpan U := by
    rw [slice_rightDerivative_parabolic hU hf hZ hD hc]
    refine (leviSpan U).add_mem ((leviSpan U).smul_mem c (hf.slice_mem 1))
      (Submodule.sum_mem _ fun i _ => coordApply_mem ?_ (hf.slice_mem 1))
    intro v hv
    simpa only [hD i v hv] using hUd i (diagBlock B Z i) v hv
  have hYmem : slice B s (dR N Y f) 1 ∈ leviSpan U := by
    have hle : orbitSpan f ≤ (leviSpan U).comap (sliceLinear s 1) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      change slice B s (R N k.val f) 1 ∈ leviSpan U
      rw [← slice_eq_slice_rightTranslation]
      exact hf.slice_mem k
    exact hle (hf.compactDerivative (compactPart_mem_skewAdjoint B X)).1
  change sliceLinear s 1 (dR N X f) ∈ leviSpan U
  rw [hX, rightDerivative_add_left, map_add]
  exact (leviSpan U).add_mem hZmem hYmem

include hU hUd in
/-- Compact slice membership in derivative-stable block spaces is preserved by right
differentiation. -/
theorem CompactSections.rightDerivative (hf : CompactSections s U f)
    (X : Matrix (Fin N) (Fin N) F) : CompactSections s U (dR N X f) := by
  refine ⟨contMDiff_rightDerivative hf.smooth X,
    fun u hu => rightDerivative_invariant hf.smooth (hf.invariant u hu) X, ?_, fun k => ?_⟩
  · exact rightDerivative_mem_kFiniteVectors (smoothScalarFunctions F N) (K F N)
      (fun _ hg => hg) (fun _ _ _ hg => hg.comp contMDiff_mul_right) ⟨hf.smooth, hf.finite⟩ X
  · rw [slice_eq_slice_rightTranslation s _ k.val, rightTranslation_rightDerivative hf.smooth]
    exact (hf.rightTranslation k).slice_rightDerivative_one hU hUd _

variable (hV : ∀ i, ∀ v ∈ V i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ v)

include hT in
private theorem slice_compactTransfer_compactDerivative (hf : CompactSections s U f)
    (hg : CompactSections s V (compactTransfer κ s T f))
    {Y : Matrix (Fin N) (Fin N) F} (hY : Y ∈ skewAdjoint (Matrix (Fin N) (Fin N) F)) :
    T (slice B s (dR N Y f) 1) = slice B s (dR N Y (compactTransfer κ s T f)) 1 := by
  funext m
  have hl := (hf.compactDerivative hY).2 ((LinearMap.proj m).comp (T.comp (sliceLinear s 1)))
  have hr := (hg.compactDerivative hY).2 ((LinearMap.proj m).comp (sliceLinear s 1))
  apply HasDerivAt.unique hl
  refine hr.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change T (slice B s (R N (expCurve F Y t) f) 1) m =
    slice B s (R N (expCurve F Y t) (compactTransfer κ s T f)) 1 m
  rw [← slice_eq_slice_rightTranslation s (compactTransfer κ s T f),
    ← slice_eq_slice_rightTranslation s f]
  exact (congrFun (slice_compactTransfer κ hT hf ⟨_, expCurve_mem_unitaryCompact hY t⟩) m).symm

/-- Each block derivative commutator takes values in the indicated span. -/
def DerivativeError (T : Module.End ℂ (B.Levi F → ℂ)) (U V Q : Coefficients F B) : Prop :=
  ∀ (Z : Matrix (Fin N) (Fin N) F) (D E : CoefficientOperators F B),
    (∀ i, ∀ v ∈ U i, D i v = rightDerivative (matrixModel F (B.size i)) (diagBlock B Z i) v) →
    (∀ i, ∀ v ∈ V i, E i v = rightDerivative (matrixModel F (B.size i)) (diagBlock B Z i) v) →
    ∀ (i : Fin B.length) (φ : B.Levi F → ℂ), φ ∈ leviSpan U →
      T (coordApply i (D i) φ) - coordApply i (E i) (T φ) ∈ leviSpan Q

variable {Q : Coefficients F B} (hcomm : DerivativeError T U V Q)

include hT hU hUd hV hcomm in
private theorem slice_compactTransfer_derivative_one (hf : CompactSections s U f)
    (hg : CompactSections s V (compactTransfer κ s T f)) (X : Matrix (Fin N) (Fin N) F) :
    slice B s (compactTransfer κ s T (dR N X f) - dR N X (compactTransfer κ s T f)) 1 ∈
      leviSpan Q := by
  let Z := X - compactPart B X
  let Y := compactPart B X
  have hX : X = Z + Y := (sub_add_cancel _ _).symm
  have hZ : Z.BlockTriangular B.coordinateBlock := blockTriangular_sub_compactPart B X
  obtain ⟨c, hc⟩ := exists_hasDerivAt_inducingCharacter s hZ
  choose D hD using fun i => exists_linear_rightDerivative (U i) (hU i) (diagBlock B Z i)
  choose E hE using fun i => exists_linear_rightDerivative (V i) (hV i) (diagBlock B Z i)
  have hφ := hf.slice_mem (1 : K F N)
  have hs : slice B s (compactTransfer κ s T f) 1 = T (slice B s f 1) :=
    slice_compactTransfer κ hT hf (1 : K F N)
  have hZmem : T (slice B s (dR N Z f) 1) -
      slice B s (dR N Z (compactTransfer κ s T f)) 1 ∈ leviSpan Q := by
    rw [slice_rightDerivative_parabolic hU hf hZ hD hc,
      slice_rightDerivative_parabolic hV hg hZ hE hc, hs, map_add, map_smul, map_sum,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun i _ => hcomm Z D E hD hE i _ hφ
  have hYeq : T (slice B s (dR N Y f) 1) = slice B s (dR N Y (compactTransfer κ s T f)) 1 :=
    slice_compactTransfer_compactDerivative κ hT hf hg (compactPart_mem_skewAdjoint B X)
  have hTd : slice B s (compactTransfer κ s T (dR N X f)) 1 = T (slice B s (dR N X f) 1) :=
    slice_compactTransfer κ hT (hf.rightDerivative hU hUd X) (1 : K F N)
  change sliceLinear s 1 (compactTransfer κ s T (dR N X f) - dR N X (compactTransfer κ s T f)) ∈ _
  rw [map_sub, sliceLinear_apply, hTd, ← sliceLinear_apply, hX]
  simp only [rightDerivative_add_left, map_add, sliceLinear_apply, hYeq, add_sub_add_right_eq_sub]
  exact hZmem

include hT hU hUd hV hcomm in
/-- The derivative of compact transfer agrees with transfer of the derivative on compact
slices modulo the span containing the blockwise commutators. -/
theorem slice_compactTransfer_derivative (hf : CompactSections s U f)
    (hg : CompactSections s V (compactTransfer κ s T f)) (X : Matrix (Fin N) (Fin N) F)
    (k : K F N) :
    slice B s (compactTransfer κ s T (dR N X f) - dR N X (compactTransfer κ s T f)) k.val ∈
      leviSpan Q := by
  rw [slice_eq_slice_rightTranslation s _ k.val, map_sub,
    ← compactTransfer_rightTranslation κ hT (hf.rightDerivative hU hUd X) k,
    rightTranslation_rightDerivative hf.smooth, rightTranslation_rightDerivative hg.smooth,
    ← compactTransfer_rightTranslation κ hT hf k]
  have hk := hg.rightTranslation k
  rw [← compactTransfer_rightTranslation κ hT hf k] at hk
  exact slice_compactTransfer_derivative_one κ hT hU hUd hV hcomm (hf.rightTranslation k) hk _

end Derivatives

section Induction

/-- Every slice of a unipotent-invariant function is a Levi translate of a compact slice,
with the scalar from normalized induction. -/
theorem slice_eq_translate_compact (κ : CompactFactor F N)
    (hf : ∀ u ∈ B.unipotentSubgroup F, ∀ g, f (u * g) = f g) (g : G N F) :
    slice B s f g = inducingCharacter B s (κ.leviPart B g) •
      fun m => slice B s f (κ.part g) (m * κ.leviPart B g) := by
  funext m
  have hum : B.leviEmbedding F m * g =
      (B.leviInParabolic F m * κ.parabolicPart B g : B.parabolic F).val * κ.part g := by
    rw [Subgroup.coe_mul, BlockShape.leviInParabolic_val, mul_assoc, κ.parabolicPart_mul_part]
  have hproj : B.leviProjection F (B.leviInParabolic F m * κ.parabolicPart B g) =
      m * κ.leviPart B g := by
    rw [map_mul, BlockShape.leviProjection_section]
    rfl
  obtain ⟨v, hv, hpar⟩ := eq_unipotent_mul_leviEmbedding
    (B.leviInParabolic F m * κ.parabolicPart B g)
  simp only [slice, hum, hpar, mul_assoc, hf v hv, hproj, Pi.smul_apply, smul_eq_mul]
  rw [inducingCharacter_mul]
  field_simp [inducingCharacter_ne_zero s m, inducingCharacter_ne_zero s (κ.leviPart B g)]

theorem blockKFinite_derivativeStable (A : Blocks F B) :
    DerivativeStable (fun i => (A i).KFinite) := by
  intro i X v hv
  refine ⟨(A i).derivative X v hv.1, ?_⟩
  exact rightDerivative_mem_kFiniteVectors (A i).space _ (A i).smooth
    (fun k _ w hw => (A i).translate k w hw) hv X

theorem compactSections_of_mem_inducedKFinite {A : Blocks F B} (hf : f ∈ inducedKFinite A s) :
    CompactSections s (fun i => (A i).KFinite) f := by
  refine ⟨hf.1.1, (hf.1.2 []).1, hf.2, fun k => ?_⟩
  rw [slice_eq_slice_rightTranslation s f k.val]
  have hk := rightTranslation_mem_kFiniteFunctions (inducedSpace A s) (K F N)
    (fun k _ _ hw => rightTranslation_mem_inducedSpace hw k) hf k.2
  exact mem_leviSpan_kFinite ((hk.1.2 []).2 1)
    (finiteDimensional_slice_translates ((mem_kFiniteVectors_iff _ _ _).mp hk.2))

/-- Smooth, compact-finite functions with compact slices in derivative-stable coefficient
subspaces of the inducing blocks belong to the scalar induced module. -/
theorem CompactSections.mem_inducedKFinite (κ : CompactFactor F N) {A : Blocks F B}
    (hUA : ∀ i, U i ≤ (A i).KFinite) (hUd : DerivativeStable U) (hf : CompactSections s U f) :
    f ∈ inducedKFinite A s := by
  have hs : ∀ i, ∀ v ∈ U i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ v :=
    fun i v hv => (A i).smooth v (hUA i hv).1
  have hall (Xs : List (Matrix (Fin N) (Fin N) F)) :
      CompactSections s U (iteratedRightDerivative F Xs f) := by
    induction Xs with
    | nil => exact hf
    | cons X Xs ih => exact ih.rightDerivative hs hUd X
  refine ⟨⟨hf.smooth, fun Xs => ?_⟩, hf.finite⟩
  refine ⟨(hall Xs).invariant, fun g => ?_⟩
  rw [leviProduct_eq_leviSpan, slice_eq_translate_compact κ (hall Xs).invariant]
  exact (leviSpan fun i => (A i).space).smul_mem _
    (translate_mem_leviSpan (fun i v hv => (A i).translate _ v hv)
      (leviSpan_mono (fun i v hv => (hUA i hv).1) ((hall Xs).slice_mem ⟨κ.part g, κ.part_mem g⟩)))

end Induction

end Langlands.NormalizedIntertwining.Archimedean.BlockInductionExactness
