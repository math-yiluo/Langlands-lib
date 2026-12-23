import Langlands.GroupScheme.Dynamic.UnipotentSolvable
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Matrix.CharP

/-! # The exponent of the points of dynamic unipotent subgroups in characteristic `p`

Over a field of characteristic `p`, the points of the unipotent subgroup `U(χ)` of a cocharacter
`χ` of an affine group scheme of finite type have exponent a power of `p` that depends only on
the group scheme. The matrix computation is that a matrix vanishing on the entries `(i, j)` with
`e i ≤ e j` is nilpotent of order at most the size of the matrix.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GeneralLinear

variable {n : Type} [Fintype n] [DecidableEq n]

section Matrix

variable {A : Type*} [CommRing A] (e : n → ℤ)

/-- The number of distinct values of `e` that are at most `e i`. -/
def weightRank (i : n) : ℕ :=
  ((Finset.univ.image e).filter (· ≤ e i)).card

omit [DecidableEq n] in
theorem one_le_weightRank (i : n) : 1 ≤ weightRank e i :=
  Finset.card_pos.mpr ⟨e i, by simp⟩

omit [DecidableEq n] in
theorem weightRank_le_card (i : n) : weightRank e i ≤ Fintype.card n :=
  (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))

omit [DecidableEq n] in
theorem weightRank_lt_weightRank {i j : n} (h : e i < e j) : weightRank e i < weightRank e j := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨e j, by simp, by simpa using h⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, hx.2.trans h.le⟩

/-- A matrix vanishing on the entries `(i, j)` with `e i ≤ e j` raises the weight rank: a
nonzero entry of its `k`-th power at `(i, j)` forces `weightRank e j + k ≤ weightRank e i`. -/
theorem weightRank_add_le_of_pow_apply_ne_zero {M : Matrix n n A}
    (hM : ∀ i j, e i ≤ e j → M i j = 0) (k : ℕ) :
    ∀ i j, (M ^ k) i j ≠ 0 → weightRank e j + k ≤ weightRank e i := by
  induction k with
  | zero =>
    intro i j hij
    rw [pow_zero] at hij
    by_cases h : i = j
    · subst h
      simp
    · exact absurd (Matrix.one_apply_ne h) hij
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply] at hij
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    have h1 := ih i l (left_ne_zero_of_mul hl)
    have h2 : e j < e l := by
      by_contra h
      exact right_ne_zero_of_mul hl (hM l j (not_lt.mp h))
    have h3 := weightRank_lt_weightRank e h2
    omega

/-- A matrix vanishing on the entries `(i, j)` with `e i ≤ e j` is nilpotent of order at most
the size of the matrix. -/
theorem pow_card_eq_zero_of_apply_eq_zero {M : Matrix n n A}
    (hM : ∀ i j, e i ≤ e j → M i j = 0) : M ^ Fintype.card n = 0 := by
  ext i j
  by_contra h
  have h1 := weightRank_add_le_of_pow_apply_ne_zero e hM _ i j h
  have h2 := one_le_weightRank e j
  have h3 := weightRank_le_card e i
  omega

/-- In characteristic `p`, the elements of the block unipotent subgroup of `GL_n` have exponent
`p ^ E` as soon as `p ^ E` is at least the size `n` of the matrices. -/
theorem pow_eq_one_of_mem_blockUnipotentSubgroup (p : ℕ) [Fact p.Prime] [CharP A p] {E : ℕ}
    (hE : Fintype.card n ≤ p ^ E) {g : GL n A} (hg : g ∈ blockUnipotentSubgroup A e) :
    g ^ (p ^ E) = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  · have hN : ∀ i j, e i ≤ e j → ((g : Matrix n n A) - 1) i j = 0 := fun i j hij => by
      rw [Matrix.sub_apply, hg i j hij, sub_self]
    have h := add_pow_char_pow_of_commute (R := Matrix n n A) p E
      (Commute.one_left ((g : Matrix n n A) - 1))
    have h1 : (1 : Matrix n n A) + ((g : Matrix n n A) - 1) = g := by abel
    rw [h1, one_pow, pow_eq_zero_of_le hE (pow_card_eq_zero_of_apply_eq_zero e hN),
      add_zero] at h
    exact h

end Matrix

section Unipotent

variable {K : Type u} [Field K]

/-- Over a field of characteristic `p`, for every cocharacter `ψ` of `GL_n` and every test
scheme `U`, the points of `U(ψ)` over `U` have exponent `p ^ E` as soon as `n ≤ p ^ E`. -/
theorem pow_eq_one_of_mem_unipotent_carrier (p : ℕ) [Fact p.Prime] [CharP K p] {E : ℕ}
    (hE : Fintype.card n ≤ p ^ E)
    (ψ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ groupScheme n (CommRingCat.of K))
    (U : Over (Spec (CommRingCat.of K))) {x : U ⟶ (groupScheme n (CommRingCat.of K)).X}
    (hx : x ∈ (Dynamic.unipotent ψ).carrier U) : x ^ (p ^ E) = 1 := by
  obtain ⟨g, e, hge⟩ := exists_matrix_innerIso_comp_eq_diagonalCocharacter ψ
  set c := constantPoint (groupScheme n (CommRingCat.of K)) (baseOfMatrix _ g) U
  have hmem : pointsEquiv n _ U (MulAut.conj c x) ∈ blockUnipotentSubgroup Γ(U.left, ⊤) e := by
    have h := (Dynamic.mem_unipotent_conj ψ (baseOfMatrix _ g)).mp hx
    rw [hge, (dynamicStatement.1 n _ e).2.2] at h
    exact h
  have hpow : pointsEquiv n _ U (MulAut.conj c x) ^ (p ^ E) = 1 := by
    rcases subsingleton_or_nontrivial Γ(U.left, ⊤) with hs | hs
    · exact Units.ext (Matrix.ext fun _ _ => Subsingleton.elim _ _)
    · have hinj : Function.Injective
          ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ U.hom.appTop).hom :=
        RingHom.injective _
      have : CharP Γ(U.left, ⊤) p := charP_of_injective_ringHom hinj p
      exact pow_eq_one_of_mem_blockUnipotentSubgroup e p hE hmem
  apply (MulAut.conj c).injective
  apply (pointsEquiv n _ U).injective
  rw [map_pow, map_pow, hpow, map_one, map_one]

end Unipotent

end Langlands.GroupScheme.GeneralLinear

namespace Langlands.GroupScheme.Dynamic

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}

/-- Over a field of characteristic `p`, for every affine group scheme `G` locally of finite type
there is `E` such that for every cocharacter `χ` of `G` and every test scheme `U`, the points of
`U(χ)` over `U` have exponent dividing `p ^ E`. -/
theorem exists_pow_eq_one_of_mem_unipotent [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ E : ℕ, ∀ (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G) (U : Over (Spec (CommRingCat.of K)))
      (x : U ⟶ G.X), x ∈ (unipotent χ).carrier U → x ^ (p ^ E) = 1 := by
  obtain ⟨N, ρ, hρ⟩ := affineLinearEmbeddingStatement K G inferInstance inferInstance
  have hmono : Mono ρ.hom.hom.left := by
    have : IsClosedImmersion ρ.hom.hom.left := hρ
    infer_instance
  have hN : Fintype.card (Fin N) ≤ p ^ N := by
    rw [Fintype.card_fin]
    exact (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  refine ⟨N, fun χ U x hx => ?_⟩
  let f : (U ⟶ G.X) →* (U ⟶ (GeneralLinear.groupScheme (Fin N) (CommRingCat.of K)).X) :=
    { toFun := fun x => x ≫ ρ.hom.hom
      map_one' := MonObj.one_comp _
      map_mul' := fun x y => MonObj.mul_comp _ _ _ }
  have hf : Function.Injective f := by
    intro x y hxy
    apply Over.OverMorphism.ext
    exact (cancel_mono ρ.hom.hom.left).1 (congrArg CommaMorphism.left hxy)
  apply hf
  rw [map_pow, map_one]
  exact GeneralLinear.pow_eq_one_of_mem_unipotent_carrier p hN (χ ≫ ρ) U
    (unipotent_le_comap χ ρ U hx)

end Langlands.GroupScheme.Dynamic
