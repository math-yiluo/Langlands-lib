import Langlands.Covering.BrylinskiDeligne.HigherRankSteinbergWeyl
import Langlands.Covering.BrylinskiDeligne.SteinbergRootGroupRootSubgroups
import Langlands.GroupScheme.Rational.RootFactorPairConsequences
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-!
# Simple Weyl conjugation in a group with Steinberg relations

Steinberg's Lemma 37(a),(b) for simple roots in a `RootGroup D M`, and Lemma 37(c) for simple roots
in the form it takes under relation (C). Conjugation by the Weyl word
of a simple root `i` sends the root element `x_j(t)` to `x_{s_i j}(c t)` for a unit `c`
determined by the Chevalley data (`SimpleWeylConj`). For `j ≠ ±i` this follows from (A) and (B);
for `j = ±i` it follows from (A) and (B) for an indecomposable root system of rank at least two,
and from the rank-one relation (B′) for any root system.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne.SteinbergRootGroup

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open Langlands.Covering.BrylinskiDeligne.HigherRankSteinberg (pointMatrix pointMatrix_injective
  pointMatrix_steinbergX pointMatrix_corootPt root_negIndex height_lt_of_root_eq reflect_opp
  isPos_opp_iff positiveHeight positiveHeight_closed)

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y}
  {b : P.Base} [Finite J] [P.IsReduced] {D : ChevalleyLieData P b} {k : Type u} [Field k]
  {M : D.toChevalleyData.ChevGroup k} (R : RootGroup D M)

local notation "opp" => negIndex P
local notation "rootSign" => fun j =>
  ChevalleyData.signUnit (k := k) (D.toChevalleyData.steinbergSign j)

section MatrixScale

variable (D)

private theorem exists_matrix_conj_scale (i : b.support) (a : kˣ) (j : J) :
    ∃ c : kˣ, ∀ t : k,
      (D.toChevalleyData.torusHom (ChevalleyData.corootChar (P := P) i a) *
          D.toChevalleyData.wn i) *
        D.toChevalleyData.x j ((rootSign j : k) * t) *
        (D.toChevalleyData.torusHom (ChevalleyData.corootChar (P := P) i a) *
          D.toChevalleyData.wn i)⁻¹ =
      D.toChevalleyData.x (P.reflectionPerm i j)
        ((rootSign (P.reflectionPerm i j) : k) * ((c : k) * t)) := by
  let r := P.reflectionPerm i j
  let χ := ChevalleyData.corootChar (P := P) i a
  obtain ⟨ε, hε, hconj⟩ := D.toChevalleyData.wn_conj_x (K := k) i j
  have hu : ∃ ε' : ℤˣ, (ε' : ℤ) = ε := by
    rcases hε with rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨-1, rfl⟩
  obtain ⟨ε', rfl⟩ := hu
  let s := ChevalleyData.signUnit (k := k) ε'
  let c : kˣ := (rootSign r)⁻¹ * χ (Multiplicative.ofAdd (P.root r)) * s * rootSign j
  refine ⟨c, fun t => ?_⟩
  let C := D.toChevalleyData
  change (C.torusHom χ * C.wn i) * C.x j ((rootSign j : k) * t) *
    (C.torusHom χ * C.wn i)⁻¹ = C.x r ((rootSign r : k) * ((c : k) * t))
  calc
    _ = C.torusHom χ * (C.wn i * C.x j ((rootSign j : k) * t) * (C.wn i)⁻¹) *
        (C.torusHom χ)⁻¹ := by group
    _ = C.torusHom χ * C.x r ((s : k) * ((rootSign j : k) * t)) * (C.torusHom χ)⁻¹ :=
      congrArg (fun z => C.torusHom χ * z * (C.torusHom χ)⁻¹) (hconj _)
    _ = _ := by
      rw [C.torusHom_conj_x]
      apply congrArg (C.x r)
      simp only [c, Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]

/-- The scalar by which the matrix of a simple Weyl word `w_i(a)` acts on the signed root
coordinates of the root `j`. -/
def weylScale (i : b.support) (a : kˣ) (j : J) : kˣ :=
  (exists_matrix_conj_scale D i a j).choose

end MatrixScale

/-- A simple Weyl word goes to the matrix `h_i(a) n_i` of the Chevalley model. -/
@[simp] theorem matrixProjection_w_simple (i : b.support) (a : kˣ) :
    matrixProjection R (w R i a) =
      D.toChevalleyData.torusHom (ChevalleyData.corootChar (P := P) i a) *
        D.toChevalleyData.wn i := by
  have hw : matrixProjection R (w R i (1 : kˣ)) = D.toChevalleyData.wn i := by
    simp only [w_def, map_mul, matrixProjection_x,
      D.toChevalleyData.steinbergSign_simple i, D.toChevalleyData.steinbergSign_opposite_simple i,
      D.toChevalleyData.wn_eq]
    simp [ChevalleyData.signUnit, negIndex_apply]
  rw [w_eq_h_mul, map_mul, matrixProjection_h, hw]

theorem matrixProjection_simple_conj (i : b.support) (a : kˣ) (j : J) (t : k) :
    matrixProjection R (w R i a * x R j t * (w R i a)⁻¹) =
      matrixProjection R (x R (P.reflectionPerm i j) ((weylScale D i a j : k) * t)) := by
  simp only [map_mul, map_inv, matrixProjection_w_simple, matrixProjection_x]
  exact (exists_matrix_conj_scale D i a j).choose_spec t

omit [Finite J] [P.IsReduced] in
private theorem simple_ne_opp_simple (i j : b.support) : (i : J) ≠ opp (j : J) := by
  intro he
  have hpos : b.IsPos (opp (j : J)) := by
    rw [← he]
    exact b.isPos_of_mem_support i.property
  exact (isPos_opp_iff (b := b) (j : J)).mp hpos (b.isPos_of_mem_support j.property)

/-- The integral height obtained by killing the first coroot direction in the second pairing. -/
private def separatingHeight (i j : J) : X →+ ℤ :=
  (2 : ℤ) • (P.toLinearMap.flip (P.coroot j)).toAddMonoidHom -
    P.pairing i j • (P.toLinearMap.flip (P.coroot i)).toAddMonoidHom

omit [Finite J] [P.IsReduced] in
theorem separatingHeight_apply (i j : J) (z : X) :
    separatingHeight (P := P) i j z = 2 * P.toLinearMap z (P.coroot j) -
      P.pairing i j * P.toLinearMap z (P.coroot i) := by
  simp [separatingHeight]

omit [Finite J] [P.IsReduced] in
private theorem separatingHeight_root_left (i j : J) :
    separatingHeight (P := P) i j (P.root i) = 0 := by
  rw [separatingHeight_apply, RootPairing.root_coroot_eq_pairing, RootPairing.root_coroot_eq_pairing,
    RootPairing.pairing_same]
  ring

private theorem separatingHeight_pos {i j : J} (hji : j ≠ i) (hj : j ≠ opp i) :
    0 < separatingHeight (P := P) i j (P.root j) := by
  let _ : Module.IsTorsionFree ℤ X := ChevalleyData.isTorsionFree_weight P
  have h4 : P.coxeterWeightIn ℤ i j < 4 := lt_of_le_of_ne (P.coxeterWeightIn_le_four ℤ i j)
    (P.coxeterWeightIn_ne_four ℤ hji.symm (root_ne_neg_root_of_ne_negIndex hj))
  have he := P.algebraMap_coxeterWeightIn ℤ i j
  rw [Algebra.algebraMap_self, RingHom.id_apply, RootPairing.coxeterWeight] at he
  rw [he] at h4
  rw [separatingHeight_apply, RootPairing.root_coroot_eq_pairing, RootPairing.root_coroot_eq_pairing,
    RootPairing.pairing_same]
  omega

omit [Finite J] [P.IsReduced] in
private theorem height_reflect {height : X →+ ℤ} {i : J} (hi : height (P.root i) = 0) (j : J) :
    height (P.root (P.reflectionPerm i j)) = height (P.root j) := by
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root, map_sub, map_zsmul,
    hi, smul_zero, sub_zero]

/-- The two root subgroups on a zero-height axis normalize the positive-height subgroup. -/
theorem root_pair_normalizes {height : X →+ ℤ} {i : J} (hi : height (P.root i) = 0) :
    (rootsSub R {i, opp i}) ≤
      Subgroup.normalizer (↑(rootsSub R (positiveHeight (P := P) height)) : Set R.G) := by
  have hz : ∀ j ∈ ({i, opp i} : Set J), height (P.root j) = 0 := by
    rintro j (rfl | h)
    · exact hi
    · have he : j = opp i := h
      rw [he, root_negIndex, map_neg, hi, neg_zero]
  apply rootsSub_normalizes R
  · intro j hj r hr hOpp
    change 0 < height (P.root r) at hr
    rw [hOpp, root_negIndex, map_neg, hz j hj, neg_zero] at hr
    exact lt_irrefl _ hr
  · intro j hj r hr a c _ hc q hq
    change 0 < height (P.root r) at hr
    change 0 < height (P.root q)
    rw [hq, map_add, map_nsmul, map_nsmul, hz j hj, smul_zero, zero_add, nsmul_eq_mul]
    exact mul_pos (by exact_mod_cast (show 0 < c by omega)) hr

theorem w_mem_root_pair (i : J) (a : kˣ) : w R i a ∈ rootsSub R {i, opp i} := by
  rw [w_def]
  exact (rootsSub R _).mul_mem ((rootsSub R _).mul_mem (x_mem R (by simp) _)
    (x_mem R (by simp) _)) (x_mem R (by simp) _)

/-- Weyl conjugation on a root off the axis follows from injectivity on a positive root set. -/
theorem simpleWeyl_conj_off_axis (i : b.support) (a : kˣ) (j : J) (t : k)
    (hji : j ≠ (i : J)) (hjo : j ≠ opp i) :
    w R i a * x R j t * (w R i a)⁻¹ =
      x R (P.reflectionPerm i j) ((weylScale D i a j : k) * t) := by
  let height := separatingHeight (P := P) i j
  have hi : height (P.root i) = 0 := separatingHeight_root_left (P := P) (i : J) j
  have hj : 0 < height (P.root j) := separatingHeight_pos hji hjo
  have hr : 0 < height (P.root (P.reflectionPerm i j)) := by
    rw [height_reflect hi j]
    exact hj
  apply matrixProjection_injOn_rootsSub R (positiveHeight_closed (P := P) height)
  · exact (Subgroup.mem_normalizer_iff.mp (root_pair_normalizes R hi (w_mem_root_pair R i a)) _).mp
      (x_mem R (S := positiveHeight (P := P) height) hj t)
  · exact x_mem R (S := positiveHeight (P := P) height) hr _
  · exact matrixProjection_simple_conj R i a j t

omit [Finite J] in
private theorem neighbor_separates {i j₀ : b.support} (hj₀i : j₀ ≠ i) (hp : P.pairing i j₀ ≠ 0) :
    P.reflectionPerm j₀ i ≠ (i : J) ∧ P.reflectionPerm j₀ i ≠ opp i := by
  have hne : (i : J) ≠ j₀ := fun h => hj₀i (Subtype.ext h.symm)
  have hneg : (i : J) ≠ opp j₀ := simple_ne_opp_simple i j₀
  have hlin := RootPairing.IsReduced.linearIndependent P hne
    (fun he => hneg (P.root.injective (he.trans (root_negIndex (P := P) j₀).symm)))
  constructor
  · intro he
    have hr := congrArg P.root he
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root, sub_eq_self] at hr
    have heq : (0 : ℤ) • P.root i + P.pairing i j₀ • P.root j₀ = 0 := by simpa using hr
    exact hp ((LinearIndependent.pair_iff.mp hlin 0 _ heq).2)
  · intro he
    have hr := congrArg P.root he
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root, root_negIndex] at hr
    have heq : (2 : ℤ) • P.root i + (-P.pairing i j₀) • P.root j₀ = 0 := by
      rw [two_smul, neg_smul]
      calc
        _ = P.root i + (P.root i - P.pairing i j₀ • P.root j₀) := by abel
        _ = 0 := by rw [hr, add_neg_cancel]
    exact two_ne_zero ((LinearIndependent.pair_iff.mp hlin 2 _ heq).1)

section ConnectedBase

variable (hconn : b.cartanMatrix.IsIndecomposable) [Nontrivial b.support]

omit [Finite J] [P.IsReduced] in
include hconn in
private theorem exists_neighbor (i : b.support) :
    ∃ j₀ : b.support, j₀ ≠ i ∧ P.pairing i j₀ ≠ 0 := by
  classical
  by_contra h
  have hz (j : b.support) (hj : j ≠ i) : P.pairing i j = 0 := by
    by_contra hne
    exact h ⟨j, hj, hne⟩
  let block : b.support → ℕ := fun j => if j = i then 1 else 0
  have ht : b.cartanMatrix.BlockTriangular block := by
    intro j r hlt
    by_cases hj : j = i
    · subst j
      have hr : r ≠ i := by
        intro e
        subst r
        exact lt_irrefl _ hlt
      exact b.cartanMatrix_apply_eq_zero_iff_pairing.mpr (hz r hr)
    · have hzero : block j = 0 := ite_eq_right hj
      rw [hzero] at hlt
      omega
  obtain ⟨n, hn⟩ := (Matrix.isIndecomposable_iff_blockTriangular_const b.cartanMatrix).mp hconn block ht
  obtain ⟨j, hj⟩ := exists_ne i
  have hi' : block i = n := congrFun hn i
  have hj' : block j = n := congrFun hn j
  have h1 : block i = 1 := ite_eq_left rfl
  have h0 : block j = 0 := ite_eq_right hj
  omega

include hconn in
private theorem simpleWeyl_conj_on_axis (i : b.support) (a : kˣ) (j : J)
    (hj : j = (i : J) ∨ j = opp i) (t : k) :
    w R i a * x R j t * (w R i a)⁻¹ =
      x R (P.reflectionPerm i j) ((weylScale D i a j : k) * t) := by
  obtain ⟨j₀, hj₀i, hp⟩ := exists_neighbor hconn i
  have hij₀ : (j₀ : J) ≠ i := fun e => hj₀i (Subtype.ext e)
  have hoj₀ : (j₀ : J) ≠ opp i := simple_ne_opp_simple j₀ i
  have hOj : j ≠ (j₀ : J) ∧ j ≠ opp j₀ := by
    rcases hj with rfl | rfl
    · exact ⟨hij₀.symm, fun h => hoj₀ (by
        simpa only [negIndex_negIndex] using (congrArg (opp) h).symm)⟩
    · exact ⟨hoj₀.symm, fun h => hij₀.symm ((opp).injective h)⟩
  let δ := P.reflectionPerm j₀ j
  have hδ : δ ≠ (i : J) ∧ δ ≠ opp i := by
    obtain ⟨h₁, h₂⟩ := neighbor_separates hj₀i hp
    rcases hj with rfl | rfl
    · exact ⟨h₁, h₂⟩
    · change P.reflectionPerm j₀ (opp i) ≠ (i : J) ∧ P.reflectionPerm j₀ (opp i) ≠ opp i
      rw [reflect_opp]
      exact ⟨fun h => h₂ (by simpa only [negIndex_negIndex] using congrArg (opp) h),
        fun h => h₁ ((opp).injective h)⟩
  let g := w R i a
  let n := w R j₀ (1 : kˣ)
  let v : k := (weylScale D j₀ (-1 : kˣ) j : k) * t
  have htransport : x R j t = n * x R δ v * n⁻¹ := by
    have e := simpleWeyl_conj_off_axis R j₀ (-1) j t hOj.1 hOj.2
    rw [← w_inv R (j₀ : J) (1 : kˣ)] at e
    change n⁻¹ * x R j t * (n⁻¹)⁻¹ = x R δ v at e
    rw [← e]
    group
  let oldHeight := separatingHeight (P := P) j₀ j
  let height := oldHeight.comp (P.reflection i).toLinearMap.toAddMonoidHom
  have hreflect (r : J) : height (P.root (P.reflectionPerm i r)) = oldHeight (P.root r) := by
    change oldHeight (P.reflection i (P.root (P.reflectionPerm i r))) = _
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_same]
  have hj₀ : oldHeight (P.root j₀) = 0 := separatingHeight_root_left (P := P) (j₀ : J) j
  have hj₀' : height (P.root (P.reflectionPerm i j₀)) = 0 := (hreflect j₀).trans hj₀
  have hj' : 0 < oldHeight (P.root j) := separatingHeight_pos hOj.1 hOj.2
  have hδ' : 0 < height (P.root (P.reflectionPerm i δ)) := by
    rw [hreflect]
    change 0 < oldHeight (P.root (P.reflectionPerm j₀ j))
    rw [height_reflect hj₀ j]
    exact hj'
  have hj₀opp : opp (j₀ : J) ≠ (i : J) ∧ opp (j₀ : J) ≠ opp i :=
    ⟨fun he => hoj₀ (by simpa only [negIndex_negIndex] using congrArg (opp) he),
      fun he => hij₀ ((opp).injective he)⟩
  have hn : g * n * g⁻¹ ∈ rootsSub R {P.reflectionPerm i j₀, opp (P.reflectionPerm i j₀)} := by
    change MulAut.conj g n ∈ _
    rw [show n = x R j₀ (1 : k) * x R (opp j₀) (-1) * x R j₀ 1 by simp [n, w_def],
      map_mul, map_mul]
    simp only [g, MulAut.conj_apply, simpleWeyl_conj_off_axis R i a j₀ 1 hij₀ hoj₀,
      simpleWeyl_conj_off_axis R i a (opp j₀) (-1) hj₀opp.1 hj₀opp.2, reflect_opp]
    exact (rootsSub R _).mul_mem ((rootsSub R _).mul_mem (x_mem R (by simp) _)
      (x_mem R (by simp) _)) (x_mem R (by simp) _)
  apply matrixProjection_injOn_rootsSub R (positiveHeight_closed (P := P) height)
  · change g * x R j t * g⁻¹ ∈ (↑(rootsSub R (positiveHeight (P := P) height)) :
      Set R.G)
    have hδconj : g * x R δ v * g⁻¹ =
        x R (P.reflectionPerm i δ) ((weylScale D i a δ : k) * v) :=
      simpleWeyl_conj_off_axis R i a δ v hδ.1 hδ.2
    rw [htransport, show g * (n * x R δ v * n⁻¹) * g⁻¹ =
        (g * n * g⁻¹) * (g * x R δ v * g⁻¹) * (g * n * g⁻¹)⁻¹ by group, hδconj]
    exact (Subgroup.mem_normalizer_iff.mp (root_pair_normalizes R hj₀' hn) _).mp
      (x_mem R (S := positiveHeight (P := P) height) hδ' _)
  · have hpos : 0 < height (P.root (P.reflectionPerm i j)) := by
      rw [hreflect]
      exact hj'
    exact x_mem R (S := positiveHeight (P := P) height) hpos _
  · exact matrixProjection_simple_conj R i a j t

end ConnectedBase

/-- Conjugation by every simple Weyl word `w_i(a)` carries each root element `x_j(t)` to the
reflected root element, with the scalar `weylScale` read off in the Chevalley model. -/
def SimpleWeylConj : Prop :=
  ∀ (i : b.support) (a : kˣ) (j : J) (t : k),
    w R i a * x R j t * (w R i a)⁻¹ = x R (P.reflectionPerm i j) ((weylScale D i a j : k) * t)

/-- For an indecomposable root system of rank at least two, relations (A) and (B) give the
simple Weyl conjugation formula. -/
theorem simpleWeylConj_of_indecomposable (hconn : b.cartanMatrix.IsIndecomposable)
    [Nontrivial b.support] : SimpleWeylConj R := by
  intro i a j t
  by_cases h : j = (i : J) ∨ j = opp i
  · exact simpleWeyl_conj_on_axis R hconn i a j h t
  · exact simpleWeyl_conj_off_axis R i a j t (fun h₁ => h (Or.inl h₁)) (fun h₂ => h (Or.inr h₂))

section Points

variable (M)

private theorem signedPoint_injective (j : J) : Function.Injective (M.steinbergX j) := by
  intro s t e
  have he := congrArg (pointMatrix D M) e
  rw [pointMatrix_steinbergX, pointMatrix_steinbergX] at he
  exact mul_left_cancel₀ (Units.ne_zero (rootSign j)) (D.toChevalleyData.x_injective j he)

private theorem point_simple_conj (i : b.support) (a : kˣ) (j : J) (t : k) :
    M.steinbergW i a * M.steinbergX j t * (M.steinbergW i a)⁻¹ =
      M.steinbergX (P.reflectionPerm i j) ((weylScale D i a j : k) * t) := by
  apply pointMatrix_injective D M
  have he := matrixProjection_simple_conj (chevRootGroup D M) i a j t
  simp only [matrixProjection, MonoidHom.comp_apply, map_mul, map_inv, projection_w,
    RootGroup.projection_root] at he
  simpa only [map_mul, map_inv] using he

end Points

/-- The scalar of a simple Weyl conjugation is determined by any conjugation formula for the
same root. -/
theorem weylScale_eq_of_conj {i : b.support} {a : kˣ} {j : J} {e : k}
    (he : w R i a * x R j 1 * (w R i a)⁻¹ = x R (P.reflectionPerm i j) e) :
    (weylScale D i a j : k) = e := by
  have h₁ := congrArg R.projection he
  simp only [map_mul, map_inv, projection_w, R.projection_root] at h₁
  rw [point_simple_conj M, mul_one] at h₁
  exact signedPoint_injective M _ h₁

/-- Relation (B′) of Steinberg's rank-one branch, which conjugates `x_i(t)` by `w_i(a)` into
`x_{-i}(-a⁻² t)` for simple `i`, gives the simple Weyl conjugation formula without any hypothesis
on the root system. -/
theorem simpleWeylConj_of_self
    (hself : ∀ (i : b.support) (a : kˣ) (t : k),
      w R i a * x R i t * (w R i a)⁻¹ = x R (opp i) (-(((a⁻¹ : kˣ) : k) ^ 2) * t)) :
    SimpleWeylConj R := by
  intro i a j t
  by_cases hj : j = (i : J) ∨ j = opp i
  · rcases hj with rfl | rfl
    · have key (s : k) : w R i a * x R i s * (w R i a)⁻¹ =
          x R (P.reflectionPerm i i) (-(((a⁻¹ : kˣ) : k) ^ 2) * s) := by
        rw [← negIndex_apply]
        exact hself i a s
      rw [weylScale_eq_of_conj R (key 1), mul_one]
      exact key t
    · have hidx : P.reflectionPerm i (opp i) = i := by
        rw [reflect_opp, ← negIndex_apply, negIndex_negIndex]
      have key (s : k) : w R i a * x R (opp i) s * (w R i a)⁻¹ =
          x R (P.reflectionPerm i (opp i)) (-((a : k) ^ 2) * s) := by
        rw [hidx]
        have e := hself i (-a) (-((a : k) ^ 2) * s)
        rw [← w_inv R (i : J) a, inv_inv] at e
        have hs : -((((-a)⁻¹ : kˣ) : k) ^ 2) * (-((a : k) ^ 2) * s) = s := by
          have ha : (a : k) ≠ 0 := a.ne_zero
          rw [Units.val_inv_eq_inv_val, Units.val_neg]
          field_simp
        rw [hs] at e
        rw [← e]
        group
      rw [weylScale_eq_of_conj R (key 1), mul_one]
      exact key t
  · exact simpleWeyl_conj_off_axis R i a j t (fun h₁ => hj (Or.inl h₁)) (fun h₂ => hj (Or.inr h₂))

/-- Conjugation on the root defining a simple Weyl word has the rank-one parameter. -/
theorem SimpleWeylConj.conj_self {R : RootGroup D M} (hW : SimpleWeylConj R)
    (i : b.support) (a : kˣ) (t : k) :
    w R i a * x R i t * (w R i a)⁻¹ = x R (opp i) (-(((a⁻¹ : kˣ) : k) ^ 2) * t) := by
  rw [hW]
  have he := point_simple_conj M i a i t
  rw [ChevalleyData.ChevGroup.steinbergW_inv, M.steinbergW_conj] at he
  exact congrArg (x R (opp i)) ((signedPoint_injective M (opp i)) he.symm)

section OppositeScalars

variable [Module.Finite ℤ X] [Module.Free ℤ X] (M)

private theorem signedPoint_mem_root (j : J) (t : k) :
    M.steinbergX j t ∈ (RelativeRoot.subgroup M.t (ChevalleyData.charOf k (P.root j))).carrier
      (Over.mk (𝟙 _)) := by
  let _ : IsAffineHom M.H.X.hom := M.affine
  let _ : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
  let _ : Smooth M.H.X.hom := M.smooth
  exact M.rootPt_mem j (((D.toChevalleyData.steinbergSign j : ℤ) : k) * t)

include M in
/-- The two signed scalars of opposite roots are inverse units. -/
theorem weylScale_opp (i : b.support) (a : kˣ) (j : J) :
    weylScale D i a (opp j) = (weylScale D i a j)⁻¹ := by
  let _ : IsAffineHom M.H.X.hom := M.affine
  let _ : IsClosedImmersion M.t.hom.hom.left := M.isMaximalTorus.2.1
  let r := P.reflectionPerm i j
  let c := weylScale D i a j
  let d := weylScale D i a (opp j)
  let rootChar := ChevalleyData.charOf k (P.root (opp r))
  let u := M.steinbergX (opp r) (-(d : k))
  let p := (M.steinbergX r (c : k), M.steinbergX r (c : k))
  let q := (M.steinbergX r ((d⁻¹ : kˣ) : k), M.steinbergX r ((d⁻¹ : kˣ) : k))
  have hrootChar : rootChar ≠ 0 := by
    intro h
    apply P.ne_zero (opp r)
    apply (ChevalleyData.charEquiv k (X := X)).injective
    rw [ChevalleyData.charEquiv_apply, map_zero]
    exact h
  have hneg : -rootChar = ChevalleyData.charOf k (P.root r) := by
    change - ChevalleyData.charOfHom k (P.root (opp r)) = ChevalleyData.charOfHom k (P.root r)
    rw [root_negIndex, map_neg, neg_neg]
  have hu : u ∈ (RelativeRoot.subgroup M.t rootChar).carrier (Over.mk (𝟙 _)) := signedPoint_mem_root M _ _
  have hu1 : u ≠ 1 := by
    intro he
    rw [← M.steinbergX_zero (opp r)] at he
    exact (neg_ne_zero.mpr (Units.ne_zero d)) ((signedPoint_injective M (opp r)) he)
  have hmem (t : k) : M.steinbergX r t ∈
      (RelativeRoot.subgroup M.t (-rootChar)).carrier (Over.mk (𝟙 _)) := by
    rw [hneg]
    exact signedPoint_mem_root M r t
  have hp : RelativeRoot.IsOppositeFactorPair M.t rootChar u p := by
    refine ⟨hmem _, hmem _, ?_⟩
    let n := M.steinbergW i a
    have hn := M.steinbergW_mem_normalizerPoints i a
    have hj := M.steinbergW_mem_normalizerPoints j (1 : kˣ)
    have hpw : n * M.steinbergW j 1 * n⁻¹ = p.1 * u * p.2 := by
      change MulAut.conj n (M.steinbergW j 1) = _
      rw [ChevalleyData.ChevGroup.steinbergW, map_mul, map_mul]
      simp only [n, MulAut.conj_apply, point_simple_conj M, reflect_opp, Units.val_one,
        inv_one, mul_one, mul_neg, p, u, r, c, d]
    rw [← hpw]
    exact (normalizerPoints M.t).mul_mem ((normalizerPoints M.t).mul_mem hn hj)
      ((normalizerPoints M.t).inv_mem hn)
  have hq : RelativeRoot.IsOppositeFactorPair M.t rootChar u q := by
    refine ⟨hmem _, hmem _, ?_⟩
    simpa only [ChevalleyData.ChevGroup.steinbergW, inv_inv, q, u] using
      M.steinbergW_mem_normalizerPoints r d⁻¹
  have he := RelativeRoot.IsOppositeFactorPair.eq M.t
    (ChevalleyData.isSplitTorus_Tk k P) hrootChar hu hu1 hp hq
  have hc : c = d⁻¹ := Units.ext ((signedPoint_injective M r) (congrArg Prod.fst he))
  change d = c⁻¹
  rw [hc, inv_inv]

end OppositeScalars

/-- Transporting both opposite root lines with reciprocal scales transports the Weyl word. -/
theorem conj_w_of_conj_x {g : R.G} {j r : J} {c : kˣ} (a : kˣ)
    (hj : ∀ t : k, g * x R j t * g⁻¹ = x R r ((c : k) * t))
    (ho : ∀ t : k, g * x R (opp j) t * g⁻¹ = x R (opp r) (((c⁻¹ : kˣ) : k) * t)) :
    g * w R j a * g⁻¹ = w R r (c * a) := by
  change MulAut.conj g (w R j a) = _
  simp only [w_def, map_mul, MulAut.conj_apply, hj, ho, ← Units.val_inv_eq_inv_val,
    _root_.mul_inv_rev, Units.val_mul, mul_neg, mul_comm]

/-- Transporting Weyl words with a common scale transports the corresponding torus word; this
uses relation (C). -/
theorem conj_h_of_conj_w (hC : (chevalleySteinbergData D .atLeastTwo).SatisfiesTorusRelations R.root)
    {g : R.G} {j r : J} {c : kˣ} (a : kˣ)
    (hw : ∀ t : kˣ, g * w R j t * g⁻¹ = w R r (c * t)) :
    g * h R j a * g⁻¹ = h R r a := by
  have hdef (j' : J) (t : kˣ) : h R j' t = w R j' t * (w R j' (1 : kˣ))⁻¹ := by
    rw [w_eq_h_mul R j' t, mul_inv_cancel_right]
  change MulAut.conj g (h R j a) = _
  rw [hdef j a]
  simp only [map_mul, map_inv, MulAut.conj_apply, hw, mul_one]
  rw [mul_comm c a, w_eq_h_mul R r (a * c), h_mul R hC, w_eq_h_mul R r c]
  group

section ConjugatingWords

variable [Module.Finite ℤ X] [Module.Free ℤ X] {R}

/-- A simple Weyl representative conjugates the Weyl words with the signed root scale. -/
theorem SimpleWeylConj.conj_w (hW : SimpleWeylConj R) (i : b.support) (a : kˣ) (j : J)
    (t : kˣ) :
    w R i a * w R j t * (w R i a)⁻¹ = w R (P.reflectionPerm i j) (weylScale D i a j * t) := by
  apply conj_w_of_conj_x
  · exact hW i a j
  · intro s
    rw [hW, reflect_opp, weylScale_opp M]

/-- A simple Weyl representative reflects the root of a torus word; this uses relation (C). -/
theorem SimpleWeylConj.conj_h (hW : SimpleWeylConj R)
    (hC : (chevalleySteinbergData D .atLeastTwo).SatisfiesTorusRelations R.root)
    (i : b.support) (a : kˣ) (j : J) (t : kˣ) :
    w R i a * h R j t * (w R i a)⁻¹ = h R (P.reflectionPerm i j) t :=
  conj_h_of_conj_w R hC t (hW.conj_w i a j)

end ConjugatingWords

end Langlands.Covering.BrylinskiDeligne.SteinbergRootGroup
