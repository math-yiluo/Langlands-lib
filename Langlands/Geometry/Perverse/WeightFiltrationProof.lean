import Langlands.Geometry.Perverse.WeightFiltration
import Langlands.Geometry.Perverse.ArithmeticExtensionsProof

/-! # Ordering pure factors by splitting inversions

This file proves `WeightFiltrationStatement`. The general part works in any
triangulated category with a family `P` of object properties indexed by real
weights such that every morphism from an object of `P v` to the shift by one of
an object of `P w` vanishes when `v < w`. Under this hypothesis a finite iterated
extension of objects of the `P w` can be rearranged so that the weights of its
successive factors are nondecreasing, by swapping adjacent factors out of order. -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj ZeroObject

namespace Langlands.Geometry.Perverse

section

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- If every morphism from an object of `Q` to the shift by one of an object of `P`
vanishes, then a distinguished triangle with first term in `P` and third term in `Q` splits,
so its middle term also has a distinguished triangle with first term in `Q` and third term
in `P`. -/
private lemma swapExtensions (P Q : ObjectProperty C)
    (hz : ∀ A B, Q A → P B → ∀ d : A ⟶ B⟦(1 : ℤ)⟧, d = 0) :
    P.extensionProduct Q ≤ Q.extensionProduct P := by
  intro X h
  obtain ⟨B, A, f, g, d, hT, hB, hA⟩ := h
  obtain ⟨e, _, _⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT (hz A B hA hB d)
  obtain ⟨Y, f', g', hT'⟩ := distinguished_cocone_triangle₂ (0 : B ⟶ A⟦(1 : ℤ)⟧)
  obtain ⟨e', _, _⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT' rfl
  exact (Q.extensionProduct P).prop_of_iso (e' ≪≫ biprod.braiding A B ≪≫ e.symm)
    ⟨A, B, f', g', 0, hT', hA, hB⟩

variable (P : ℝ → ObjectProperty C)

/-- A series with `m` factors of nondecreasing weights bounded above by `w`. -/
private def orderedSeries : ℕ → ℝ → ObjectProperty C
  | 0, _ => fun K ↦ IsZero K
  | m + 1, w => fun K ↦ ∃ s ≤ w, (orderedSeries m s).extensionProduct (P s) K

/-- Raising the weight bound enlarges the ordered series. -/
private lemma orderedSeries_mono (m : ℕ) {v w : ℝ} (h : v ≤ w) :
    orderedSeries P m v ≤ orderedSeries P m w := by
  cases m with
  | zero => exact le_rfl
  | succ m =>
    rintro X ⟨s, hs, hX⟩
    exact ⟨s, hs.trans h, hX⟩

variable [IsTriangulated C]

/-- The middle term of a distinguished triangle whose first term is an ordered series with
`m` factors bounded by `w` and whose third term lies in `P v`, where `v ≤ w`, is an ordered
series with `m + 1` factors bounded by `w`. -/
private lemma insertFactor
    (hz : ∀ v w, v < w → ∀ A B, P v A → P w B → ∀ d : A ⟶ B⟦(1 : ℤ)⟧, d = 0)
    (m : ℕ) (v w : ℝ) (h : v ≤ w) :
    (orderedSeries P m w).extensionProduct (P v) ≤ orderedSeries P (m + 1) w := by
  induction m generalizing w with
  | zero => exact fun X hX ↦ ⟨v, h, hX⟩
  | succ m ih =>
    rintro X ⟨Y, Z, f, g, d, ht, hY, hZ⟩
    obtain ⟨s, hs, hS⟩ := hY
    by_cases hsv : s ≤ v
    · exact ⟨v, h, Y, Z, f, g, d, ht, ⟨s, hsv, hS⟩, hZ⟩
    have hvs := lt_of_not_ge hsv
    have hx : ((orderedSeries P m s).extensionProduct (P s)).extensionProduct (P v) X :=
      ⟨Y, Z, f, g, d, ht, hS, hZ⟩
    rw [ObjectProperty.extensionProduct_assoc] at hx
    have hx' : (orderedSeries P m s).extensionProduct ((P v).extensionProduct (P s)) X := by
      obtain ⟨D, E, i, j, c, hc, hD, hE⟩ := hx
      exact ⟨D, E, i, j, c, hc, hD, swapExtensions _ _ (hz v s hvs) E hE⟩
    rw [← ObjectProperty.extensionProduct_assoc] at hx'
    obtain ⟨D, E, i, j, c, hc, hD, hE⟩ := hx'
    exact ⟨s, hs, D, E, i, j, c, hc, ih s hvs.le D hD, hE⟩

/-- If every object of `R` lies in some `P w`, every object of
`R.extensionProductIter m` is an ordered series with `m + 1` factors for some bound. -/
private lemma orderFactors
    (hz : ∀ v w, v < w → ∀ A B, P v A → P w B → ∀ d : A ⟶ B⟦(1 : ℤ)⟧, d = 0)
    (R : ObjectProperty C) (hr : ∀ K, R K → ∃ w, P w K)
    (m : ℕ) (K : C) (hK : R.extensionProductIter m K) :
    ∃ w, orderedSeries P (m + 1) w K := by
  induction m generalizing K with
  | zero =>
    obtain ⟨w, hw⟩ := hr K hK
    exact ⟨w, w, le_rfl, _, _, _, _, _, inv_rot_of_distTriang _ (contractible_distinguished K),
      Functor.map_isZero _ (isZero_zero C), hw⟩
  | succ m ih =>
    rw [ObjectProperty.extensionProductIter_succ'] at hK
    obtain ⟨A, B, f, g, d, ht, hA, hB⟩ := hK
    obtain ⟨w, hw⟩ := ih A hA
    obtain ⟨v, hv⟩ := hr B hB
    exact ⟨max w v, insertFactor P hz (m + 1) v _ (le_max_right w v) K
      ⟨A, B, f, g, d, ht, orderedSeries_mono P _ (le_max_left w v) A hw, hv⟩⟩

omit [IsTriangulated C] in
/-- Unfold an ordered series with `m` factors into an indexed sequence of objects starting
at zero and ending at `K`, with a monotone sequence of weights and a distinguished triangle
for each step whose third term lies in `P` at the corresponding weight. -/
private lemma expandSeries (m : ℕ) (w : ℝ) (K : C) (hK : orderedSeries P m w K) :
    ∃ (F : ℕ → C) (a : ℕ → ℝ), IsZero (F 0) ∧ F m = K ∧ Monotone a ∧ (∀ j, a j ≤ w) ∧
      ∀ j < m, ∃ Q : C, P (a j) Q ∧
        ∃ (f : F j ⟶ F (j + 1)) (g : F (j + 1) ⟶ Q) (d : Q ⟶ (F j)⟦(1 : ℤ)⟧),
          Triangle.mk f g d ∈ distTriang _ := by
  induction m generalizing K w with
  | zero => exact ⟨fun _ ↦ K, fun _ ↦ w, hK, rfl, monotone_const, fun _ ↦ le_rfl, by simp⟩
  | succ m ih =>
    obtain ⟨s, hs, A, B, i, p, c, ht, hA, hB⟩ := hK
    obtain ⟨F, a, h₀, hF, ha, hb, hq⟩ := ih s A hA
    refine ⟨fun j ↦ if j ≤ m then F j else K, fun j ↦ if j < m then a j else s,
      by simpa, by simp, ?_, ?_, ?_⟩
    · intro j l hjl
      dsimp only
      split_ifs with hj hl
      · exact ha hjl
      · exact hb j
      · omega
      · exact le_rfl
    · intro j
      dsimp only
      split
      · exact (hb j).trans hs
      · exact hs
    · intro j hj
      let step (u : ℝ) (Y Z : C) : Prop := ∃ Q : C, P u Q ∧
        ∃ (f : Y ⟶ Z) (g : Z ⟶ Q) (d : Q ⟶ Y⟦(1 : ℤ)⟧), Triangle.mk f g d ∈ distTriang _
      change step (if j < m then a j else s) (if j ≤ m then F j else K)
        (if j + 1 ≤ m then F (j + 1) else K)
      by_cases hjm : j < m
      · rw [ite_eq_left hjm, ite_eq_left hjm.le, ite_eq_left (Nat.succ_le_of_lt hjm)]
        exact hq j hjm
      · have : j = m := by omega
        subst j
        rw [ite_eq_right hjm, ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self m), hF]
        exact ⟨B, hB, i, p, c, ht⟩

/-- If `R` holds for a zero object, the property of lying in some finite iterated extension
product of `R` contains zero, is closed under isomorphisms and is closed under extensions. -/
private lemma finiteExtensions (R : ObjectProperty C) (hz : R 0) :
    ExtensionStable (fun K ↦ ∃ m : ℕ, R.extensionProductIter m K) := by
  let S : ObjectProperty C := fun K ↦ ∃ m : ℕ, R.extensionProductIter m K
  have : R.ContainsZero := ⟨0, isZero_zero _, hz⟩
  have : S.IsClosedUnderIsomorphisms := by
    constructor
    rintro X Y e ⟨m, hm⟩
    have hX := R.monotone'_extensionProductIter (Nat.le_succ m) X hm
    refine ⟨m + 1, ?_⟩
    rw [ObjectProperty.extensionProductIter_succ] at hX ⊢
    exact ObjectProperty.prop_of_iso _ e hX
  refine ⟨⟨0, isZero_zero _, 0, hz⟩, ‹S.IsClosedUnderIsomorphisms›,
    ObjectProperty.IsTriangulatedClosed₂.mk' (P := S) ?_⟩
  rintro T ht ⟨m, hm⟩ ⟨l, hl⟩
  refine ⟨m + 1 + l, ?_⟩
  rw [R.extensionProductIter_add (n' := m) rfl]
  exact ⟨T.obj₁, T.obj₃, T.mor₁, T.mor₂, T.mor₃, ht, hm, hl⟩

end

attribute [local instance 30000] adicDerived

/-- Under the vanishing of arithmetic extensions of a lighter pure object by a heavier one in
perverse degree `n`, having pure factors in that degree is equivalent to having a filtration
with nondecreasing weights, and the latter property is stable under extensions. -/
theorem weightFiltration : WeightFiltrationStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ ι n hv
  let t := middleTStructure ℓ X.left (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0)
  let P : ℝ → ObjectProperty (Db ℓ X.left) := fun w A ↦
    t.IsLE A n ∧ t.IsGE A n ∧ ArithmeticPure ι w X A
  let R : ObjectProperty (Db ℓ X.left) := fun A ↦
    t.IsLE A n ∧ t.IsGE A n ∧ ∃ w, ArithmeticPure ι w X A
  have hz : R 0 := by
    obtain ⟨_, _, _⟩ := ((arithmeticExtensions k ℓ X).2 ι 0).2.2
    exact ⟨t.isLE_of_isZero (isZero_zero _) _, t.isGE_of_isZero (isZero_zero _) _,
      0, (show ObjectProperty (Db ℓ X.left) from ArithmeticPure ι 0 X).prop_of_isZero
        (isZero_zero _)⟩
  have stable : ExtensionStable (HasPureFactors ι X n) := finiteExtensions R hz
  have he : ∀ K, HasPureFactors ι X n K ↔ ArithmeticWeightFiltration ι X n K := by
    intro K
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨w, hw⟩ := orderFactors P
        (fun v w h A B a b ↦ hv v w h A B a.1 a.2.1 b.1 b.2.1 a.2.2 b.2.2)
        R (fun A h ↦ by
          obtain ⟨hl, hg, w, hw⟩ := h
          exact ⟨w, hl, hg, hw⟩) m K hm
      obtain ⟨F, a, h₀, hF, ha, _, hq⟩ := expandSeries P _ w K hw
      refine ⟨m + 1, F, a, h₀, hF, ha, ?_, ?_⟩
      · intro j hj
        induction j with
        | zero => exact ⟨t.isLE_of_isZero h₀ _, t.isGE_of_isZero h₀ _⟩
        | succ j ih =>
          obtain ⟨hl, hg⟩ := ih (Nat.le_of_succ_le hj)
          obtain ⟨Q, ⟨h₁, h₂, _⟩, f, g, d, ht⟩ := hq j hj
          exact ⟨t.isLE₂ _ ht n hl h₁, t.isGE₂ _ ht n hg h₂⟩
      · intro j hj
        obtain ⟨Q, ⟨hl, hg, hp⟩, hs⟩ := hq j hj
        exact ⟨Q, hl, hg, hp, hs⟩
    · rintro ⟨m, F, a, h₀, rfl, _, _, hs⟩
      let S : ObjectProperty (Db ℓ X.left) := HasPureFactors ι X n
      obtain ⟨_, _, _⟩ := stable
      suffices ∀ i ≤ m, S (F i) from this m le_rfl
      intro i hi
      induction i with
      | zero => exact S.prop_of_isZero h₀
      | succ i ih =>
        obtain ⟨Q, hl, hg, hp, f, g, d, ht⟩ := hs i hi
        have hQ : R Q := ⟨hl, hg, a i, hp⟩
        have hS : S Q := ⟨0, hQ⟩
        exact S.ext_of_isTriangulatedClosed₂ _ ht (ih (Nat.le_of_succ_le hi)) hS
  refine ⟨he, ?_⟩
  rw [show ArithmeticWeightFiltration ι X n = HasPureFactors ι X n from
    funext fun K ↦ propext (he K).symm]
  exact stable

end Langlands.Geometry.Perverse
