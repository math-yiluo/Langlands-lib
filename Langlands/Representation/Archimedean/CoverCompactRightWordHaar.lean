import Langlands.Representation.Archimedean.CoverCompactLeftWords
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral

/-! # Compact right word derivatives and Haar integration by parts -/

set_option autoImplicit false

noncomputable section

open Function Langlands.Analysis MeasureTheory Multiplicative
open scoped InnerProductSpace

namespace Langlands.RealReductive.RealReductiveGroup

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  [CompactSpace (R.coverMaximalCompact p)]
  (hp : IsFiniteCentralCover p)

local notation "K" => R.coverMaximalCompact p
local notation "𝔨" => R.realKAlgebra
local notation "γ" => R.compactOneParameter p

section Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Iterated derivatives of the right translation orbit in the supremum norm. -/
def coverCompactRightWordDerivative : List 𝔨 → C(K, V) → C(K, V)
  | [], u => u
  | X :: w, u => deriv (fun t : ℝ => compactRightTranslate (γ X (ofAdd t))
      (coverCompactRightWordDerivative w u)) 0

/-- A family with the right derivative property is the family of iterated right derivatives
of its empty word. -/
theorem eq_coverCompactRightWordDerivative_of_family (D : List 𝔨 → C(K, V))
    (hD : ∀ X w, HasDerivAt (fun t : ℝ => compactRightTranslate (γ X (ofAdd t)) (D w))
      (D (X :: w)) 0) (w : List 𝔨) :
    D w = R.coverCompactRightWordDerivative p w (D []) := by
  induction w with
  | nil => rfl
  | cons X w ih =>
    rw [coverCompactRightWordDerivative, ← ih, (hD X w).deriv]

omit [CompactSpace (R.coverMaximalCompact p)] in
/-- Concatenation of words corresponds to composition of the right derivatives. -/
theorem coverCompactRightWordDerivative_append (l w : List 𝔨) (u : C(K, V)) :
    R.coverCompactRightWordDerivative p (l ++ w) u =
      R.coverCompactRightWordDerivative p l (R.coverCompactRightWordDerivative p w u) := by
  induction l with
  | nil => rfl
  | cons X l ih =>
    simp only [List.cons_append, coverCompactRightWordDerivative, ih]

include hp in
/-- The canonical right words of a smooth compact function satisfy the orbit derivative
relations. -/
theorem hasDerivAt_coverCompactRightWordDerivative (u : C(K, V))
    (hu : IsSmoothAlong γ u) (X : 𝔨) (w : List 𝔨) :
    HasDerivAt (fun t : ℝ => compactRightTranslate (γ X (ofAdd t))
      (R.coverCompactRightWordDerivative p w u))
      (R.coverCompactRightWordDerivative p (X :: w) u) 0 := by
  obtain ⟨D, h₀, hD⟩ := R.exists_coverCompactRightTranslate_derivativeFamily p hp u hu
  have he (v : List 𝔨) : D v = R.coverCompactRightWordDerivative p v u := by
    rw [← h₀]
    exact R.eq_coverCompactRightWordDerivative_of_family p D hD v
  simpa only [he] using hD X w

include hp in
/-- Every right word derivative of a smooth compact function is smooth along the right orbits. -/
theorem isSmoothAlong_coverCompactRightWordDerivative (u : C(K, V))
    (hu : IsSmoothAlong γ u) (w : List 𝔨) :
    IsSmoothAlong γ (R.coverCompactRightWordDerivative p w u) := by
  apply R.isSmoothAlong_of_coverCompactRightDerivativeFamily p
    (fun l => R.coverCompactRightWordDerivative p (l ++ w) u)
  exact fun X l => R.hasDerivAt_coverCompactRightWordDerivative p hp u hu X (l ++ w)

include hp in
/-- Right word derivatives commute with pullback by left multiplication. -/
theorem coverCompactRightWordDerivative_compactLeftTranslate (u : C(K, V))
    (hu : IsSmoothAlong γ u) (k : K) (w : List 𝔨) :
    R.coverCompactRightWordDerivative p w (compactLeftTranslate k u) =
      compactLeftTranslate k (R.coverCompactRightWordDerivative p w u) := by
  let D (l : List 𝔨) := compactLeftTranslate k (R.coverCompactRightWordDerivative p l u)
  have hD (X : 𝔨) (l : List 𝔨) :
      HasDerivAt (fun t : ℝ => compactRightTranslate (γ X (ofAdd t)) (D l)) (D (X :: l)) 0 := by
    apply ((compactLeftTranslateCLM k).hasFDerivAt.comp_hasDerivAt 0
      (R.hasDerivAt_coverCompactRightWordDerivative p hp u hu X l)).congr_of_eventuallyEq
    filter_upwards with t
    ext a
    simp only [comp_def, D, compactLeftTranslateCLM_apply, compactLeftTranslate_apply,
      compactRightTranslate_apply, mul_assoc]
  exact (R.eq_coverCompactRightWordDerivative_of_family p D hD w).symm

include hp in
/-- Right word derivatives are additive on smooth inputs. -/
theorem coverCompactRightWordDerivative_add (u v : C(K, V))
    (hu : IsSmoothAlong γ u) (hv : IsSmoothAlong γ v) (w : List 𝔨) :
    R.coverCompactRightWordDerivative p w (u + v) =
      R.coverCompactRightWordDerivative p w u + R.coverCompactRightWordDerivative p w v := by
  let D (l : List 𝔨) :=
    R.coverCompactRightWordDerivative p l u + R.coverCompactRightWordDerivative p l v
  have hD (X : 𝔨) (l : List 𝔨) :
      HasDerivAt (fun t : ℝ => compactRightTranslate (γ X (ofAdd t)) (D l)) (D (X :: l)) 0 := by
    simpa only [D, ← compactRightTranslateCLM_apply, map_add] using
      (R.hasDerivAt_coverCompactRightWordDerivative p hp u hu X l).fun_add
        (R.hasDerivAt_coverCompactRightWordDerivative p hp v hv X l)
  exact (R.eq_coverCompactRightWordDerivative_of_family p D hD w).symm

include hp in
/-- Right word derivatives are homogeneous on smooth inputs. -/
theorem coverCompactRightWordDerivative_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V]
    [SMulCommClass ℝ 𝕜 V] (c : 𝕜) (u : C(K, V)) (hu : IsSmoothAlong γ u) (w : List 𝔨) :
    R.coverCompactRightWordDerivative p w (c • u) = c • R.coverCompactRightWordDerivative p w u := by
  let D (l : List 𝔨) := c • R.coverCompactRightWordDerivative p l u
  have hD (X : 𝔨) (l : List 𝔨) :
      HasDerivAt (fun t : ℝ => compactRightTranslate (γ X (ofAdd t)) (D l)) (D (X :: l)) 0 := by
    apply ((R.hasDerivAt_coverCompactRightWordDerivative p hp u hu X l).const_smul c).congr_of_eventuallyEq
    filter_upwards with t
    ext a
    rfl
  exact (R.eq_coverCompactRightWordDerivative_of_family p D hD w).symm

end Real

section Haar

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [MeasurableSpace (R.coverMaximalCompact p)] [BorelSpace (R.coverMaximalCompact p)]
  [SecondCountableTopologyEither (R.coverMaximalCompact p) V]
  (ν : Measure (R.coverMaximalCompact p)) [IsFiniteMeasure ν] [ν.IsMulRightInvariant]

local notation "J" => ContinuousMap.toLp (E := V) 2 ν ℂ
local notation "D" => R.coverCompactRightWordDerivative p

omit [IsTopologicalGroup E] [ν.IsMulRightInvariant] in
private theorem inner_toLp_eq (u v : C(K, V)) :
    ⟪J u, J v⟫_ℂ = ∫ k, ⟪u k, v k⟫_ℂ ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν u,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν v] with k hu hv
  rw [hu, hv]

include hp in
private theorem inner_toLp_coverCompactRightWordDerivative_singleton (X : 𝔨) (u v : C(K, V))
    (hu : IsSmoothAlong γ u) (hv : IsSmoothAlong γ v) :
    ⟪J (D [X] u), J v⟫_ℂ = -⟪J u, J (D [X] v)⟫_ℂ := by
  have h (f : C(K, V)) (hf : IsSmoothAlong γ f) :=
    ((J).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (R.hasDerivAt_coverCompactRightWordDerivative p hp f hf X [])
  have hconst (t : ℝ) :
      ⟪J (compactRightTranslate (γ X (ofAdd t)) u),
        J (compactRightTranslate (γ X (ofAdd t)) v)⟫_ℂ = ⟪J u, J v⟫_ℂ := by
    simp only [R.inner_toLp_eq p ν, compactRightTranslate_apply]
    exact integral_mul_right_eq_self (fun k => ⟪u k, v k⟫_ℂ) _
  have hd := HasDerivAt.inner ℂ (h u hu) (h v hv)
  have hz : (fun t : ℝ => ⟪J (compactRightTranslate (γ X (ofAdd t)) u),
      J (compactRightTranslate (γ X (ofAdd t)) v)⟫_ℂ) = fun _ => ⟪J u, J v⟫_ℂ :=
    funext hconst
  have hnil (f : C(K, V)) : D [] f = f := rfl
  simp only [comp_def, ContinuousLinearMap.coe_restrictScalars', hnil, ofAdd_zero, map_one,
    compactRightTranslate_one] at hd
  rw [hz] at hd
  have he : ⟪J u, J (D [X] v)⟫_ℂ + ⟪J (D [X] u), J v⟫_ℂ = 0 := by
    exact hd.unique (hasDerivAt_const _ _)
  linear_combination he

include hp in
/-- The Haar pairing transfers a right word to the reversed word with one minus sign for
each letter. -/
theorem inner_toLp_coverCompactRightWordDerivative (w : List 𝔨) (u v : C(K, V))
    (hu : IsSmoothAlong γ u) (hv : IsSmoothAlong γ v) :
    ⟪J (D w u), J v⟫_ℂ =
      ⟪J u, J (((-1 : ℂ) ^ w.length) • D w.reverse v)⟫_ℂ := by
  simp only [map_smul, inner_smul_right]
  induction w generalizing v with
  | nil => simp [coverCompactRightWordDerivative]
  | cons X w ih =>
    calc
      ⟪J (D (X :: w) u), J v⟫_ℂ = -⟪J (D w u), J (D [X] v)⟫_ℂ :=
        R.inner_toLp_coverCompactRightWordDerivative_singleton p hp ν X (D w u) v
          (R.isSmoothAlong_coverCompactRightWordDerivative p hp u hu w) hv
      _ = -(((-1 : ℂ) ^ w.length) * ⟪J u, J (D w.reverse (D [X] v))⟫_ℂ) := by
        rw [ih _ (R.isSmoothAlong_coverCompactRightWordDerivative p hp v hv [X])]
      _ = ((-1 : ℂ) ^ (X :: w).length) * ⟪J u, J (D (X :: w).reverse v)⟫_ℂ := by
        rw [List.reverse_cons, R.coverCompactRightWordDerivative_append p, List.length_cons,
          pow_succ, mul_neg_one, neg_mul]

end Haar

end Langlands.RealReductive.RealReductiveGroup
