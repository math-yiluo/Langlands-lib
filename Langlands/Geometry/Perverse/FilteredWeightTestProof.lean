import Langlands.Geometry.Perverse.FilteredWeightTest
import Langlands.Geometry.Perverse.ArithmeticExtensionsProof
import Langlands.Geometry.Perverse.PerverseOrthogonalityProof

/-! # Weight bounds from the vanishing of morphisms along a filtration -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

section

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  (t : TStructure C)

private lemma iso_of_zero_projection (n : ℤ) (T : Triangle C) (ht : T ∈ distTriang C)
    (h₁ : t.IsLE T.obj₁ n) (h₃ : t.IsGE T.obj₃ n) (hg : T.mor₂ = 0) :
    IsIso T.mor₁ := by
  apply (Triangle.isZero₃_iff_isIso₁ T ht).mp
  rw [IsZero.iff_id_eq_zero]
  obtain ⟨d, hd⟩ := Triangle.yoneda_exact₃ T ht (𝟙 _) (by rw [hg, zero_comp])
  rw [hd, t.zero_of_isLE_of_isGE d (n - 1) n (by omega)
    (t.isLE_shift _ n 1 (n - 1) (by omega)) h₃, comp_zero]

private lemma zero_into_previous (n : ℤ) (T : Triangle C) (ht : T ∈ distTriang C)
    (h₃ : t.IsGE T.obj₃ n) {M : C} (hM : t.IsLE M n)
    (h : ∀ g : M ⟶ T.obj₂, g = 0) (f : M ⟶ T.obj₁) : f = 0 := by
  obtain ⟨d, hd⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ ht) f (h _)
  rw [hd, t.zero_of_isLE_of_isGE d n (n + 1) (by omega) hM
    (t.isGE_shift _ n (-1) (n + 1) (by omega)), zero_comp]
  rfl

variable (U V : ℝ → ObjectProperty C)
  (hu : ∀ w, ExtensionStable (U w)) (hv : ∀ w, ExtensionStable (V w))
  (um : ∀ v w, v ≤ w → ∀ A, U v A → U w A)
  (vm : ∀ v w, v ≤ w → ∀ A, V w A → V v A)
  (n : ℤ) (m : ℕ) (F : ℕ → C) (a : ℕ → ℝ)
  (hz : IsZero (F 0)) (ha : Monotone a)
  (hf : ∀ j ≤ m, t.IsLE (F j) n ∧ t.IsGE (F j) n)
  (hs : ∀ j < m, ∃ Q : C, t.IsLE Q n ∧ t.IsGE Q n ∧ (U (a j) Q ∧ V (a j) Q) ∧
    ∃ (f : F j ⟶ F (j + 1)) (g : F (j + 1) ⟶ Q) (d : Q ⟶ (F j)⟦(1 : ℤ)⟧),
      Triangle.mk f g d ∈ distTriang _)

include hu um hz hs

private lemma upper_of_factors (w : ℝ) (i : ℕ) (hi : i ≤ m)
    (hw : ∀ j < i, a j ≤ w) : U w (F i) := by
  obtain ⟨_, _, _⟩ := hu w
  induction i with
  | zero => exact (U w).prop_of_isZero hz
  | succ i ih =>
    obtain ⟨Q, _, _, hQ, f, g, d, ht⟩ := hs i hi
    exact (U w).ext_of_isTriangulatedClosed₂ _ ht
      (ih (by omega) (fun j hj ↦ hw j (by omega)))
      (um _ _ (hw i (Nat.lt_succ_self i)) Q hQ.1)

include ha hf

private lemma upper_of_no_maps (w : ℝ) (i : ℕ) (hi : i ≤ m)
    (h : ∀ v, w < v → ∀ M, t.IsGE M n → V v M → ∀ f : F i ⟶ M, f = 0) :
    U w (F i) := by
  obtain ⟨_, _, _⟩ := hu w
  induction i with
  | zero => exact (U w).prop_of_isZero hz
  | succ i ih =>
    by_cases h' : a i ≤ w
    · exact upper_of_factors t U V hu um n m F a hz hs w _ hi
        (fun j hj ↦ (ha (Nat.le_of_lt_succ hj)).trans h')
    obtain ⟨Q, _, hq, hQ, f, g, d, ht⟩ := hs i hi
    have hf' : IsIso f := iso_of_zero_projection t n _ ht (hf i (by omega)).1 hq
      (h (a i) (lt_of_not_ge h') Q hq hQ.2 g)
    apply (U w).prop_of_iso (asIso f)
    apply ih (by omega)
    intro v hv M hM hvM p
    rw [← cancel_epi (inv f), comp_zero]
    exact h v hv M hM hvM _

include hv vm

private lemma lower_of_no_maps (w : ℝ) (i : ℕ) (hi : i ≤ m)
    (h : ∀ v, v < w → ∀ M, t.IsLE M n → U v M → ∀ f : M ⟶ F i, f = 0) :
    V w (F i) := by
  obtain ⟨_, _, _⟩ := hv w
  induction i with
  | zero => exact (V w).prop_of_isZero hz
  | succ i ih =>
    by_cases h' : w ≤ a i
    · obtain ⟨Q, _, hq, hQ, f, g, d, ht⟩ := hs i hi
      refine (V w).ext_of_isTriangulatedClosed₂ _ ht (ih (by omega) ?_) (vm _ _ h' Q hQ.2)
      intro v hv M hM hvM
      exact zero_into_previous t n _ ht hq hM (h v hv M hM hvM)
    have ub := upper_of_factors t U V hu um n m F a hz hs (a i) _ hi
      (fun j hj ↦ ha (Nat.le_of_lt_succ hj))
    apply (V w).prop_of_isZero
    rw [IsZero.iff_id_eq_zero]
    exact h (a i) (lt_of_not_ge h') _ (hf _ hi).1 ub _

end

attribute [local instance 30000] adicDerived

theorem filteredWeightTest : FilteredWeightTestStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ t ι n K hK w
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  obtain ⟨m, F, a, hz, rfl, ha, hf, hs⟩ := hK
  let U : ℝ → ObjectProperty (Db ℓ X.left) := fun v ↦ ArithmeticWeightLE ι v X
  let V : ℝ → ObjectProperty (Db ℓ X.left) := fun v ↦ ArithmeticWeightGE ι v X
  have hu : ∀ v, ExtensionStable (U v) := fun v ↦ ((arithmeticExtensions k ℓ X).2 ι v).1
  have hv : ∀ v, ExtensionStable (V v) := fun v ↦ ((arithmeticExtensions k ℓ X).2 ι v).2.1
  have um : ∀ v w, v ≤ w → ∀ A, U v A → U w A :=
    fun _ _ h _ hA ↦ WeilComplex.IsMixedOfWeightsAtMost.mono_weight hA h
  have vm : ∀ v w, v ≤ w → ∀ A, V w A → V v A :=
    fun _ _ h _ hA ↦ WeilComplex.IsMixedOfWeightsAtMost.mono_weight hA (neg_le_neg h)
  obtain ⟨h₁, h₂⟩ := hf m le_rfl
  refine ⟨⟨fun h v hv M hM hvM ↦ ?_, ?_⟩, ⟨fun h v hv M hM hvM ↦ ?_, ?_⟩⟩
  · exact ((perverseOrthogonality k ℓ X n _ _ h₁ hM).2 ι w v h hvM hv).1
  · exact upper_of_no_maps t U V hu um n m F a hz ha hf hs w m le_rfl
  · exact ((perverseOrthogonality k ℓ X n _ _ hM h₂).2 ι v w hvM h hv).1
  · exact lower_of_no_maps t U V hu hv um vm n m F a hz ha hf hs w m le_rfl

end Langlands.Geometry.Perverse
