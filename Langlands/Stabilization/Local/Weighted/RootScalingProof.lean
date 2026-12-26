import Langlands.Stabilization.Local.Weighted.RootScalingStatement

/-! # Root scaling and integral selection

Proof of `RootScalingLaws`, the root-theoretic assertions of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.8(1)–(3) and (5).
The reflection through a root depends only on its line, so it commutes with the scaling
`j(α) = B(α)⁻¹ α` by the reflection invariance of `B`; the scaled Cartan integer of a
nonorthogonal pair is the original one or that of the transposed pair, according to the
two cases of `AdmissibleB` on a component. -/

noncomputable section
open Classical Langlands.GMFamily
open scoped RealInnerProductSpace

universe u

namespace Langlands.Stabilization.Local.Weighted

section Reflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The reflection through `α` depends only on the line of `α`. -/
theorem reflect_smul_left (c : ℝ) (hc : c ≠ 0) (α β : E) :
    β - (2 * ⟪β, c • α⟫ / ⟪c • α, c • α⟫) • (c • α) =
      β - (2 * ⟪β, α⟫ / ⟪α, α⟫) • α := by
  have key : 2 * ⟪β, c • α⟫ / ⟪c • α, c • α⟫ * c = 2 * ⟪β, α⟫ / ⟪α, α⟫ := by
    simp only [real_inner_smul_left, real_inner_smul_right]
    by_cases h : ⟪α, α⟫ = 0
    · rw [h]; simp
    · field_simp
  rw [smul_smul, key]

/-- The reflection through `α` is linear. -/
theorem reflect_smul_right (c : ℝ) (α β : E) :
    c • β - (2 * ⟪c • β, α⟫ / ⟪α, α⟫) • α = c • (β - (2 * ⟪β, α⟫ / ⟪α, α⟫) • α) := by
  rw [smul_sub, smul_smul, real_inner_smul_left]
  congr 2
  ring

/-- The Cartan number of two rescaled vectors. -/
theorem cartan_inv_smul (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (α β : E) :
    2 * ⟪b⁻¹ • β, a⁻¹ • α⟫ / ⟪a⁻¹ • α, a⁻¹ • α⟫ = a / b * (2 * ⟪β, α⟫ / ⟪α, α⟫) := by
  simp only [real_inner_smul_left, real_inner_smul_right]
  by_cases h : ⟪α, α⟫ = 0
  · rw [h]; simp
  · field_simp

end Reflection

section Admissible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {R : Finset E} {B : E → ℚ}

/-- Admissibility passes to subsets: chains of nonorthogonal roots of a subset are chains of
roots of the whole set. -/
theorem AdmissibleB.mono {S : Finset E} (hB : AdmissibleB R B) (hSR : S ⊆ R) :
    AdmissibleB S B := by
  refine ⟨fun α hα => hB.1 α (hSR hα), fun α hα β hβ => hB.2.1 α (hSR hα) β (hSR hβ),
    fun α hα => ?_⟩
  have hc : ∀ β, SameComponent S α β → SameComponent R α β := fun β h =>
    Relation.ReflTransGen.mono (fun x y hxy => ⟨hSR hxy.1, hSR hxy.2.1, hxy.2.2⟩) α β h
  rcases hB.2.2 α (hSR hα) with h | h
  · exact Or.inl fun β hβ hαβ => h β (hSR hβ) (hc β hαβ)
  · exact Or.inr fun β hβ hαβ => h β (hSR hβ) (hc β hαβ)

/-- The values of an admissible function on the roots are positive reals. -/
theorem AdmissibleB.cast_pos (hB : AdmissibleB R B) {α : E} (hα : α ∈ R) :
    (0 : ℝ) < B α :=
  Rat.cast_pos.mpr (hB.1 α hα).1

/-- Scaling commutes with the root reflections. -/
theorem scaledRoot_reflect (hB : AdmissibleB R B) {α β : E} (hα : α ∈ R) (hβ : β ∈ R) :
    scaledRoot B (β - (2 * ⟪β, α⟫ / ⟪α, α⟫) • α) =
      scaledRoot B β - (2 * ⟪scaledRoot B β, scaledRoot B α⟫ /
        ⟪scaledRoot B α, scaledRoot B α⟫) • scaledRoot B α := by
  simp only [scaledRoot]
  rw [hB.2.1 α hα β hβ, reflect_smul_left _ (inv_ne_zero (hB.cast_pos hα).ne'),
    reflect_smul_right]

end Admissible

section RootSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {R : Finset E} {B : E → ℚ}

/-- Roots are nonzero. -/
theorem root_inner_self_ne_zero (hR : IsRootSet R) {α : E} (hα : α ∈ R) :
    ⟪α, α⟫ ≠ 0 :=
  inner_self_ne_zero.mpr fun h => hR.1 (h ▸ hα)

/-- The scaled Cartan numbers are integers: for a nonorthogonal pair the scaled number is the
original one when `B` is constant on the component, and the transposed one when
`B(α)/⟪α, α⟫` is. -/
theorem scaledCartan_int (hR : IsRootSet R) (hB : AdmissibleB R B) {α β : E} (hα : α ∈ R)
    (hβ : β ∈ R) :
    ∃ n : ℤ, 2 * ⟪scaledRoot B β, scaledRoot B α⟫ / ⟪scaledRoot B α, scaledRoot B α⟫ = n := by
  have hαα := root_inner_self_ne_zero hR hα
  have hββ := root_inner_self_ne_zero hR hβ
  have hBα := (hB.cast_pos hα).ne'
  have hBβ := (hB.cast_pos hβ).ne'
  simp only [scaledRoot]
  rw [cartan_inv_smul _ _ hBα hBβ]
  by_cases h0 : ⟪β, α⟫ = 0
  · exact ⟨0, by simp [h0]⟩
  have hcomp : SameComponent R α β :=
    Relation.ReflTransGen.single ⟨hα, hβ, by rwa [real_inner_comm]⟩
  rcases hB.2.2 α hα with h | h
  · obtain ⟨n, hn⟩ := hR.2.2 α hα β hβ
    refine ⟨n, ?_⟩
    rw [h β hβ hcomp, div_self hBα, one_mul, hn]
  · obtain ⟨n, hn⟩ := hR.2.2 β hβ α hα
    refine ⟨n, ?_⟩
    have hq := h β hβ hcomp
    rw [div_eq_div_iff hββ hαα] at hq
    rw [← hn, real_inner_comm α β]
    field_simp
    linear_combination (-⟪α, β⟫) * hq

/-- Scaling is injective on the roots: two roots with the same image are positively
proportional, and both cases of `AdmissibleB` force the factor to be `1`. -/
theorem scaledRoot_injOn (hR : IsRootSet R) (hB : AdmissibleB R B) :
    Set.InjOn (scaledRoot B) (R : Set E) := by
  intro α hα β hβ hj
  have hα : α ∈ R := hα
  have hβ : β ∈ R := hβ
  have hαα := root_inner_self_ne_zero hR hα
  have hBα := (hB.cast_pos hα).ne'
  have hBβ := (hB.cast_pos hβ).ne'
  simp only [scaledRoot] at hj
  have hβeq : β = ((B β : ℝ) / B α) • α := by
    have := congrArg (fun x => (B β : ℝ) • x) hj
    simp only [smul_smul, mul_inv_cancel₀ hBβ, one_smul] at this
    rw [div_eq_mul_inv]
    exact this.symm
  have hBβc : (B β : ℝ) = (B β : ℝ) / B α * B α := (div_mul_cancel₀ _ hBα).symm
  generalize hcdef : (B β : ℝ) / B α = c at hβeq hBβc
  have hc : c ≠ 0 := hcdef ▸ div_ne_zero hBβ hBα
  have hαβ : ⟪α, β⟫ ≠ 0 := by
    rw [hβeq, real_inner_smul_right]
    exact mul_ne_zero hc hαα
  have hcomp : SameComponent R α β := Relation.ReflTransGen.single ⟨hα, hβ, hαβ⟩
  have hc1 : c = 1 := by
    rcases hB.2.2 α hα with h | h
    · rw [← hcdef, h β hβ hcomp, div_self hBα]
    · have hq := h β hβ hcomp
      have hββ : ⟪β, β⟫ = c * (c * ⟪α, α⟫) := by
        rw [hβeq, real_inner_smul_left, real_inner_smul_right]
      rw [hββ, hBβc, div_eq_div_iff (mul_ne_zero hc (mul_ne_zero hc hαα)) hαα] at hq
      have : (c - 1) * (c * B α * ⟪α, α⟫) = 0 := by
        linear_combination (-1 : ℝ) * hq
      rcases mul_eq_zero.mp this with h1 | h1
      · exact sub_eq_zero.mp h1
      · exact absurd h1 (mul_ne_zero (mul_ne_zero hc hBα) hαα)
  rw [hβeq, hc1, one_smul]

/-- The coroot of `j(α)` in the Euclidean identification is `B(α) α^∨`. -/
theorem coroot_scaledRoot (hR : IsRootSet R) (hB : AdmissibleB R B) {α : E} (hα : α ∈ R) :
    (2 / ⟪scaledRoot B α, scaledRoot B α⟫) • scaledRoot B α = scaledCoroot B α := by
  have hαα := root_inner_self_ne_zero hR hα
  have hBα := (hB.cast_pos hα).ne'
  simp only [scaledRoot, scaledCoroot, real_inner_smul_left, real_inner_smul_right, smul_smul]
  congr 1
  field_simp

/-- The scaled roots form a root set. -/
theorem isRootSet_scaledRoots (hR : IsRootSet R) (hB : AdmissibleB R B) :
    IsRootSet (scaledRoots R B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    obtain ⟨α, hα, h⟩ := Finset.mem_image.mp h0
    have : α = 0 := by
      simp only [scaledRoot] at h
      exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero (hB.cast_pos hα).ne')
    exact hR.1 (this ▸ hα)
  · intro γ hγ δ hδ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hγ
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hδ
    rw [← scaledRoot_reflect hB hα hβ]
    exact Finset.mem_image_of_mem _ (hR.2.1 α hα β hβ)
  · intro γ hγ δ hδ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hγ
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hδ
    exact scaledCartan_int hR hB hα hβ

/-- A subset of the roots is a root set exactly when its image under scaling is. -/
theorem isRootSet_iff_scaledRoots (hR : IsRootSet R) (hB : AdmissibleB R B) {S : Finset E}
    (hSR : S ⊆ R) : IsRootSet S ↔ IsRootSet (scaledRoots S B) := by
  refine ⟨fun hS => isRootSet_scaledRoots hS (hB.mono hSR), fun hS => ?_⟩
  refine ⟨fun h0 => hR.1 (hSR h0), fun α hα β hβ => ?_,
    fun α hα β hβ => hR.2.2 α (hSR hα) β (hSR hβ)⟩
  have h := hS.2.1 _ (Finset.mem_image_of_mem (scaledRoot B) hα) _
    (Finset.mem_image_of_mem (scaledRoot B) hβ)
  rw [← scaledRoot_reflect hB (hSR hα) (hSR hβ)] at h
  obtain ⟨γ, hγ, hγeq⟩ := Finset.mem_image.mp h
  have := scaledRoot_injOn hR hB (hSR hγ) (hR.2.1 α (hSR hα) β (hSR hβ)) hγeq
  exact this ▸ hγ

/-- Scaling by a positive number does not change the line of a root. -/
theorem span_scaledRoot (hB : AdmissibleB R B) {α : E} (hα : α ∈ R) :
    (ℝ ∙ scaledRoot B α) = ℝ ∙ α :=
  Submodule.span_singleton_smul_eq (inv_ne_zero (hB.cast_pos hα).ne').isUnit α

/-- Scaling preserves the Levi flat of every point. -/
theorem leviSpaceOf_scaledRoots (hB : AdmissibleB R B) (h : E) :
    leviSpaceOf (scaledRoots R B) h = leviSpaceOf R h := by
  simp only [leviSpaceOf]
  apply le_antisymm
  · refine le_iInf₂ fun α hα => ?_
    rw [Finset.mem_filter] at hα
    have hmem : scaledRoot B α ∈ (scaledRoots R B).filter (fun γ => ⟪γ, h⟫ = 0) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image_of_mem _ hα.1, ?_⟩
      simp [scaledRoot, real_inner_smul_left, hα.2]
    refine (iInf₂_le _ hmem).trans (le_of_eq ?_)
    rw [span_scaledRoot hB hα.1]
  · refine le_iInf₂ fun γ hγ => ?_
    rw [Finset.mem_filter] at hγ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hγ.1
    have hmem : α ∈ R.filter (fun α => ⟪α, h⟫ = 0) := by
      rw [Finset.mem_filter]
      refine ⟨hα, ?_⟩
      have h2 := hγ.2
      simp only [scaledRoot, real_inner_smul_left, mul_eq_zero, inv_eq_zero] at h2
      exact h2.resolve_left (hB.cast_pos hα).ne'
    refine (iInf₂_le _ hmem).trans (le_of_eq ?_)
    rw [span_scaledRoot hB hα]

/-- Scaling carries the roots positive at a point to the scaled roots positive there. -/
theorem posSet_scaledRoots (hB : AdmissibleB R B) (h : E) :
    posSet (scaledRoots R B) h = scaledRoots (posSet R h) B := by
  simp only [posSet, scaledRoots, Finset.filter_image]
  congr 1
  refine Finset.filter_congr fun α hα => ?_
  simp only [scaledRoot, real_inner_smul_left]
  exact mul_pos_iff_of_pos_left (inv_pos.mpr (hB.cast_pos hα))

/-- The roots whose scaled images lie in a `ℤ`-submodule form a root set. -/
theorem isRootSet_selectedRoots (hR : IsRootSet R) (hB : AdmissibleB R B)
    (D : Submodule ℤ E) : IsRootSet (selectedRoots R B D) := by
  have hsub : selectedRoots R B D ⊆ R := Finset.filter_subset _ _
  refine ⟨fun h0 => hR.1 (hsub h0), fun α hα β hβ => ?_,
    fun α hα β hβ => hR.2.2 α (hsub hα) β (hsub hβ)⟩
  rw [selectedRoots, Finset.mem_filter] at hα hβ ⊢
  refine ⟨hR.2.1 α hα.1 β hβ.1, ?_⟩
  rw [scaledRoot_reflect hB hα.1 hβ.1]
  obtain ⟨n, hn⟩ := scaledCartan_int hR hB hα.1 hβ.1
  rw [hn, Int.cast_smul_eq_zsmul]
  exact sub_mem hβ.2 (zsmul_mem hα.2 n)

end RootSet

section Restriction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {B : E → ℚ}

/-- The roots whose scaled restrictions to `a` are integral multiples of `v` form a root set. -/
theorem isRootSet_multipleRootsB (hR : IsRootSet R) (hB : AdmissibleB R B)
    (a : Submodule ℝ E) (v : a) : IsRootSet (multipleRootsB R B a v) := by
  have hsub : multipleRootsB R B a v ⊆ R := Finset.filter_subset _ _
  refine ⟨fun h0 => hR.1 (hsub h0), fun α hα β hβ => ?_,
    fun α hα β hβ => hR.2.2 α (hsub hα) β (hsub hβ)⟩
  rw [multipleRootsB, Finset.mem_filter] at hα hβ ⊢
  obtain ⟨k, hk⟩ := hα.2
  obtain ⟨m, hm⟩ := hβ.2
  refine ⟨hR.2.1 α hα.1 β hβ.1, ?_⟩
  obtain ⟨n, hn⟩ := scaledCartan_int hR hB hα.1 hβ.1
  refine ⟨m - n * k, ?_⟩
  simp only [restrictedRoot] at hk hm ⊢
  rw [scaledRoot_reflect hB hα.1 hβ.1, hn, map_sub, map_smul, hk, hm,
    Int.cast_smul_eq_zsmul, smul_smul, sub_smul]

/-- A root with zero restriction to `a` lies in `multipleRootsB R B a v`: its scaled
restriction is `0 • v`. -/
theorem mem_multipleRootsB_of_restrictedRoot_eq_zero (a : Submodule ℝ E) (v : a) {α : E}
    (hα : α ∈ R) (h0 : restrictedRoot a α = 0) : α ∈ multipleRootsB R B a v := by
  rw [multipleRootsB, Finset.mem_filter]
  refine ⟨hα, 0, ?_⟩
  simp only [restrictedRoot, scaledRoot] at h0 ⊢
  rw [zero_smul, map_smul, h0, smul_zero]

end Restriction

/-- **MW II.1.8(1)–(3) and (5).** Scaling by an admissible function is injective on the
roots and gives a root system with the coroots `B(α) α^∨`; it detects the root subsystems,
preserves Levi flats and positive sets, and the two integral selections are root systems on
which `B` remains admissible. -/
theorem rootScalingLaws : RootScalingLaws.{u} := by
  intro E _ _ _ R B hR hB
  exact ⟨scaledRoot_injOn hR hB, isRootSet_scaledRoots hR hB,
    fun α hα => coroot_scaledRoot hR hB hα,
    fun S hSR => isRootSet_iff_scaledRoots hR hB hSR,
    fun h => ⟨leviSpaceOf_scaledRoots hB h, posSet_scaledRoots hB h⟩,
    fun D => ⟨isRootSet_selectedRoots hR hB D, hB.mono (Finset.filter_subset _ _)⟩,
    fun a v => ⟨isRootSet_multipleRootsB hR hB a v, hB.mono (Finset.filter_subset _ _),
      fun α hα h0 => mem_multipleRootsB_of_restrictedRoot_eq_zero a v hα h0⟩⟩

end Langlands.Stabilization.Local.Weighted

#check @Langlands.Stabilization.Local.Weighted.rootScalingLaws
