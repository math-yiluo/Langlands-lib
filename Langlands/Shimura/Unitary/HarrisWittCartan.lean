import Langlands.Shimura.Unitary.HarrisWittCenterFiniteness
import Mathlib.Algebra.Order.Interval.Finset.Basic

/-! # A regular Cartan element refining the Harris split element -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Shimura

open Langlands.Algebra.RankOneMatrix
open Langlands.Algebra.ParabolicCenterProjection
  (exists_centerProjection parabolicCenterProjectionFinite positiveRightIdeal)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] (d : I) (r : ℕ)
local notation "J" => Fin (r + 2)
local notation "Mat" => Matrix J J ℂ
local notation "𝔤" => HarrisLieAlgebra (r + 2) I
local notation "𝔩" => harrisWittLevi d r
local notation "a" => (0 : J)
local notation "b" => Fin.last (r + 1)
local notation "U" => UniversalEnvelopingAlgebra ℂ

private def placeCoordinates (i : I) : Mat ≃ₐ[ℂ] Mat :=
  if i = d then (wittConjugation (harrisWitt_indices_ne r)).symm else AlgEquiv.refl

/-- Change to Witt coordinates at the distinguished place of the Harris Lie algebra. -/
def harrisWittCoordinates : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤 where
  toFun X := HarrisLieAlgebra.mk X.factor (fun i => placeCoordinates d r i (X.matrices i))
  invFun X := HarrisLieAlgebra.mk X.factor (fun i => (placeCoordinates d r i).symm (X.matrices i))
  left_inv X := HarrisLieAlgebra.ext rfl (funext fun i => AlgEquiv.symm_apply_apply _ _)
  right_inv X := HarrisLieAlgebra.ext rfl (funext fun i => AlgEquiv.apply_symm_apply _ _)
  map_add' X Y := HarrisLieAlgebra.ext rfl (funext fun i => map_add (placeCoordinates d r i) _ _)
  map_smul' c X := HarrisLieAlgebra.ext rfl (funext fun i => map_smul (placeCoordinates d r i) _ _)
  map_lie' {X Y} := by
    apply HarrisLieAlgebra.ext
    · rfl
    · funext i
      change placeCoordinates d r i (X.matrices i * Y.matrices i - Y.matrices i * X.matrices i) =
        placeCoordinates d r i (X.matrices i) * placeCoordinates d r i (Y.matrices i) -
          placeCoordinates d r i (Y.matrices i) * placeCoordinates d r i (X.matrices i)
      rw [map_sub, map_mul, map_mul]

local notation "τ" => harrisWittCoordinates d r

@[simp] theorem harrisWittCoordinates_factor (X : 𝔤) : (τ X).factor = X.factor := rfl

@[simp] theorem harrisWittCoordinates_at_distinguished (X : 𝔤) :
    (τ X).matrices d = harrisWittProjection d r X := by
  change placeCoordinates d r d (X.matrices d) = _
  simp [placeCoordinates, harrisWittProjection]

theorem harrisWittCoordinates_at_other (X : 𝔤) (i : I) (hi : i ≠ d) :
    (τ X).matrices i = X.matrices i := by
  change placeCoordinates d r i (X.matrices i) = _
  simp [placeCoordinates, hi]

private def decreasingDiagonal : Mat := Matrix.diagonal fun j => -(j.val : ℂ)

/-- The same decreasing regular diagonal at each place in the adapted coordinates. -/
def harrisWittRegularElement : 𝔤 :=
  (τ).symm (HarrisLieAlgebra.mk 0 fun _ => decreasingDiagonal r)

local notation "H" => harrisWittRegularElement d r

private theorem regularBracket_entry (X : 𝔤) (i : I) (j k : J) :
    (τ ⁅H, X⁆).matrices i j k = ((k.val : ℂ) - (j.val : ℂ)) * (τ X).matrices i j k := by
  rw [LieEquiv.map_lie, HarrisLieAlgebra.matrices_lie]
  have hH : (τ H).matrices i = decreasingDiagonal r := by
    unfold harrisWittRegularElement
    rw [LieEquiv.apply_symm_apply]
    rfl
  rw [Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, hH, Matrix.sub_apply]
  simp only [decreasingDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

theorem harrisWittRegular_lie_eq_zero_iff (X : 𝔤) :
    ⁅H, X⁆ = 0 ↔ ∀ (i : I) (j k : J), j ≠ k → (τ X).matrices i j k = 0 := by
  constructor
  · intro h i j k hjk
    have he := regularBracket_entry d r X i j k
    rw [h, map_zero] at he
    change 0 = ((k.val : ℂ) - (j.val : ℂ)) * (τ X).matrices i j k at he
    have hne : (k.val : ℂ) - (j.val : ℂ) ≠ 0 := by
      intro hz
      apply hjk
      exact Fin.ext ((Nat.cast_injective (R := ℂ)) (sub_eq_zero.mp hz)).symm
    exact (mul_eq_zero.mp he.symm).resolve_left hne
  · intro h
    apply (τ).injective
    change τ ⁅H, X⁆ = τ 0
    rw [map_zero]
    apply HarrisLieAlgebra.ext
    · change (H).factor * X.factor - X.factor * (H).factor = 0
      rw [mul_comm, sub_self]
    · funext i j k
      rw [regularBracket_entry]
      by_cases hjk : j = k
      · subst k
        change ((j.val : ℂ) - (j.val : ℂ)) * (τ X).matrices i j j = 0
        rw [sub_self, zero_mul]
      · rw [h i j k hjk, mul_zero]
        rfl

/-- The abelian centralizer of the regular diagonal element. -/
def harrisWittCartan : LieSubalgebra ℂ 𝔤 where
  carrier := {X | ⁅H, X⁆ = 0}
  zero_mem' := lie_zero _
  add_mem' {X Y} hX hY := by
    change ⁅H, X + Y⁆ = 0
    rw [lie_add, hX, hY, add_zero]
  smul_mem' c X hX := by
    change ⁅H, c • X⁆ = 0
    rw [lie_smul, hX, smul_zero]
  lie_mem' {X Y} hX hY := by
    change ⁅H, ⁅X, Y⁆⁆ = 0
    rw [leibniz_lie, hX, hY, zero_lie, lie_zero, add_zero]

local notation "𝔱" => harrisWittCartan d r

theorem harrisWittCartan_le_levi : 𝔱 ≤ 𝔩 := by
  intro X hX
  rw [mem_harrisWittLevi]
  intro j k hjk
  rw [← harrisWittCoordinates_at_distinguished]
  exact (harrisWittRegular_lie_eq_zero_iff d r X).mp hX d j k (ne_of_apply_ne _ hjk)

theorem harrisWittRegularElement_mem_levi : H ∈ 𝔩 :=
  harrisWittCartan_le_levi d r (show H ∈ 𝔱 from lie_self H)

/-- Include the regular centralizer into the split centralizer. -/
def harrisWittCartanLeviInclusion : 𝔱 →ₗ⁅ℂ⁆ 𝔩 :=
  LieSubalgebra.inclusion (harrisWittCartan_le_levi d r)

private theorem regularCentralizer_diagonal (X : 𝔤) (hX : ⁅H, X⁆ = 0) (i : I) :
    (τ X).matrices i = Matrix.diagonal fun j => (τ X).matrices i j j := by
  funext j k
  by_cases hjk : j = k
  · subst k
    simp
  · rw [(harrisWittRegular_lie_eq_zero_iff d r X).mp hX i j k hjk,
      Matrix.diagonal_apply_ne _ hjk]

theorem harrisWittCartan_abelian (X Y : 𝔱) : ⁅X, Y⁆ = 0 := by
  apply Subtype.ext
  change ⁅(X : 𝔤), (Y : 𝔤)⁆ = 0
  apply (τ).injective
  change τ ⁅(X : 𝔤), (Y : 𝔤)⁆ = τ 0
  rw [LieEquiv.map_lie, map_zero]
  apply HarrisLieAlgebra.ext
  · change X.1.factor * Y.1.factor - Y.1.factor * X.1.factor = 0
    rw [mul_comm, sub_self]
  · funext i
    rw [HarrisLieAlgebra.matrices_lie, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply,
      regularCentralizer_diagonal d r X X.2 i, regularCentralizer_diagonal d r Y Y.2 i,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have h : (fun j : J => (τ X).matrices i j j * (τ Y).matrices i j j) =
        (fun j : J => (τ Y).matrices i j j * (τ X).matrices i j j) :=
      funext fun _ => mul_comm _ _
    rw [h, sub_self]
    rfl

private def regularComponent (k : ℤ) (X : 𝔤) : 𝔤 :=
  (τ).symm (HarrisLieAlgebra.mk (if k = 0 then X.factor else 0) fun i j l =>
    if (l.val : ℤ) - (j.val : ℤ) = k then (τ X).matrices i j l else 0)

private theorem regularComponent_eigen (k : ℤ) (X : 𝔤) :
    ⁅H, regularComponent d r k X⁆ = (k : ℂ) • regularComponent d r k X := by
  apply (τ).injective
  change τ ⁅H, regularComponent d r k X⁆ = τ ((k : ℂ) • regularComponent d r k X)
  rw [map_smul]
  apply HarrisLieAlgebra.ext
  · have hfac : (regularComponent d r k X).factor = if k = 0 then X.factor else 0 := rfl
    change (H).factor * (regularComponent d r k X).factor -
      (regularComponent d r k X).factor * (H).factor =
        (k : ℂ) * (regularComponent d r k X).factor
    rw [mul_comm, sub_self, hfac]
    split
    · simp_all
    · simp
  · funext i j l
    rw [regularBracket_entry]
    change ((l.val : ℂ) - (j.val : ℂ)) * (τ (regularComponent d r k X)).matrices i j l =
      (k : ℂ) * (τ (regularComponent d r k X)).matrices i j l
    unfold regularComponent
    rw [LieEquiv.apply_symm_apply]
    let c := if (l.val : ℤ) - (j.val : ℤ) = k then (τ X).matrices i j l else 0
    change ((l.val : ℂ) - (j.val : ℂ)) * c = (k : ℂ) * c
    by_cases h : (l.val : ℤ) - (j.val : ℤ) = k
    · have hc : (l.val : ℂ) - (j.val : ℂ) = (k : ℂ) := by exact_mod_cast h
      rw [hc]
    · simp [c, h]

private def regularDegreeRange : Finset ℤ := Finset.Icc (-(r + 1 : ℤ)) (r + 1)

private theorem sum_regularComponents (X : 𝔤) :
    ∑ k ∈ regularDegreeRange r, regularComponent d r k X = X := by
  have hmem (j l : J) : (l.val : ℤ) - (j.val : ℤ) ∈ regularDegreeRange r := by
    simp only [regularDegreeRange, Finset.mem_Icc]
    have hj := j.isLt
    have hl := l.isLt
    omega
  apply (τ).injective
  change τ (∑ k ∈ regularDegreeRange r, regularComponent d r k X) = τ X
  rw [map_sum]
  apply HarrisLieAlgebra.ext
  · let ev : 𝔤 →+ ℂ :=
      { toFun := HarrisLieAlgebra.factor, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change ev (∑ k ∈ regularDegreeRange r, τ (regularComponent d r k X)) = ev (τ X)
    rw [map_sum]
    change ∑ k ∈ regularDegreeRange r, (if k = 0 then X.factor else 0) = X.factor
    have h0 : (0 : ℤ) ∈ regularDegreeRange r := by simpa using hmem (0 : J) 0
    simp [h0]
  · funext i j l
    let ev : 𝔤 →+ ℂ :=
      { toFun := fun Y => Y.matrices i j l, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change ev (∑ k ∈ regularDegreeRange r, τ (regularComponent d r k X)) = ev (τ X)
    rw [map_sum]
    simp only [regularComponent, LieEquiv.apply_symm_apply]
    change ∑ k ∈ regularDegreeRange r,
      (if (l.val : ℤ) - (j.val : ℤ) = k then (τ X).matrices i j l else 0) =
        (τ X).matrices i j l
    simp [hmem]

theorem span_integral_harrisWittRegular_eigenvectors :
    Submodule.span ℂ {X : 𝔤 | ∃ k : ℤ, ⁅H, X⁆ = (k : ℂ) • X} = ⊤ := by
  apply top_unique
  intro X _
  rw [← sum_regularComponents d r X]
  exact Submodule.sum_mem _ fun k _ => Submodule.subset_span ⟨k, regularComponent_eigen d r k X⟩

/-- The regular diagonal also grades the split centralizer. -/
def harrisWittLeviRegularElement : 𝔩 := ⟨H, harrisWittRegularElement_mem_levi d r⟩

theorem harrisWittCartanLeviInclusion_range_iff (X : 𝔩) :
    X ∈ Set.range (harrisWittCartanLeviInclusion d r) ↔
      ⁅harrisWittLeviRegularElement d r, X⁆ = 0 := by
  constructor
  · rintro ⟨Y, rfl⟩
    exact Subtype.ext Y.2
  · intro h
    exact ⟨⟨X.1, congrArg Subtype.val h⟩, Subtype.ext rfl⟩

theorem span_integral_harrisWittLeviRegular_eigenvectors :
    Submodule.span ℂ {X : 𝔩 | ∃ k : ℤ,
      ⁅harrisWittLeviRegularElement d r, X⁆ = (k : ℂ) • X} = ⊤ := by
  apply top_unique
  intro X _
  let C (k : ℤ) : 𝔩 := ⟨regularComponent d r k X, by
    rw [mem_harrisWittLevi]
    intro j l hjl
    rw [← harrisWittCoordinates_at_distinguished, regularComponent, LieEquiv.apply_symm_apply]
    change (if (l.val : ℤ) - (j.val : ℤ) = k then (τ X).matrices d j l else 0) = 0
    rw [harrisWittCoordinates_at_distinguished, (mem_harrisWittLevi d r X).mp X.2 _ _ hjl]
    simp⟩
  have hsum : ∑ k ∈ regularDegreeRange r, C k = X := by
    apply Subtype.ext
    change (𝔩).incl (∑ k ∈ regularDegreeRange r, C k) = (𝔩).incl X
    rw [map_sum]
    exact sum_regularComponents d r X
  rw [← hsum]
  exact Submodule.sum_mem _ fun k _ => Submodule.subset_span
    ⟨k, Subtype.ext (regularComponent_eigen d r k X)⟩

private theorem splitWeight_antitone : Antitone (weight a b) := by
  intro j l hjl
  by_cases hj : j = a
  · rw [hj, weight_left]
    exact weight_le_one _ _ _
  by_cases hl : l = b
  · rw [hl, weight_right (harrisWitt_indices_ne r)]
    exact neg_one_le_weight _ _ _
  have hl' : l ≠ a := by
    intro h
    exact hj (le_antisymm (h ▸ hjl) (Fin.zero_le _))
  have hj' : j ≠ b := by
    intro h
    exact hl (le_antisymm (Fin.le_last _) (h ▸ hjl))
  simp [weight, hj, hj', hl, hl']

private theorem regularEigen_entry (X : 𝔤) (c : ℂ) (h : ⁅H, X⁆ = c • X)
    (i : I) (j l : J) :
    ((l.val : ℂ) - (j.val : ℂ)) * (τ X).matrices i j l = c * (τ X).matrices i j l := by
  rw [← regularBracket_entry d r X, h, map_smul]
  rfl

private theorem regularPositive_entry_eq_zero (X : 𝔤) (k : ℕ)
    (h : ⁅H, X⁆ = ((k + 1 : ℕ) : ℂ) • X) (i : I) (j l : J) (hle : l ≤ j) :
    (τ X).matrices i j l = 0 := by
  have hentry := regularEigen_entry d r X _ h i j l
  have hn : (l.val : ℂ) - (j.val : ℂ) - ((k + 1 : ℕ) : ℂ) ≠ 0 := by
    intro hz
    have hr := congrArg Complex.re hz
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Nat.cast_add,
      Nat.cast_one, Complex.one_re, Complex.zero_re] at hr
    have hle' : (l.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hle
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  exact (mul_eq_zero.mp (show _ * (τ X).matrices i j l = 0 by
    rw [sub_mul, hentry, sub_self])).resolve_left hn

private def leviComponent (X : 𝔤) : 𝔤 :=
  (τ).symm (HarrisLieAlgebra.mk X.factor fun i j l =>
    if i = d ∧ weight a b j ≠ weight a b l then 0 else (τ X).matrices i j l)

private theorem leviComponent_entry (X : 𝔤) (i : I) (j l : J) :
    (τ (leviComponent d r X)).matrices i j l =
      if i = d ∧ weight a b j ≠ weight a b l then 0 else (τ X).matrices i j l := by
  unfold leviComponent
  rw [LieEquiv.apply_symm_apply]
  rfl

private theorem leviComponent_mem (X : 𝔤) : leviComponent d r X ∈ 𝔩 := by
  rw [mem_harrisWittLevi]
  intro j l hjl
  rw [← harrisWittCoordinates_at_distinguished, leviComponent_entry, ite_eq_left ⟨rfl, hjl⟩]

private theorem leviComponent_eigen (X : 𝔤) (c : ℂ) (h : ⁅H, X⁆ = c • X) :
    ⁅H, leviComponent d r X⁆ = c • leviComponent d r X := by
  apply (τ).injective
  change τ ⁅H, leviComponent d r X⁆ = τ (c • leviComponent d r X)
  rw [map_smul]
  apply HarrisLieAlgebra.ext
  · have hf := congrArg HarrisLieAlgebra.factor h
    exact hf
  · funext i j l
    rw [regularBracket_entry]
    change ((l.val : ℂ) - (j.val : ℂ)) * (τ (leviComponent d r X)).matrices i j l =
      c * (τ (leviComponent d r X)).matrices i j l
    rw [leviComponent_entry]
    split
    · rw [mul_zero, mul_zero]
    · exact regularEigen_entry d r X c h i j l

/-- Every positive integral regular weight vector is the sum of a positive
weight vector in the Levi and an element of the split positive Lie algebra. -/
theorem harrisWittRegular_positive_decomposition (X : 𝔤) (k : ℕ)
    (h : ⁅H, X⁆ = ((k + 1 : ℕ) : ℂ) • X) :
    ∃ (Y : 𝔩) (Z : harrisWittPositive d r), X = (Y : 𝔤) + (Z : 𝔤) ∧
      ⁅harrisWittLeviRegularElement d r, Y⁆ = ((k + 1 : ℕ) : ℂ) • Y := by
  let Y : 𝔩 := ⟨leviComponent d r X, leviComponent_mem d r X⟩
  let M : Mat := fun j l =>
    if weight a b j = weight a b l then 0 else (τ X).matrices d j l
  have hM : M ∈ positive a b := by
    rw [mem_positive]
    intro j l hle
    change (if weight a b j = weight a b l then 0 else (τ X).matrices d j l) = 0
    by_cases he : weight a b j = weight a b l
    · rw [ite_eq_left he]
    · rw [ite_eq_right he]
      have hlj : l ≤ j := le_of_not_ge fun hjl => he
        (le_antisymm hle (splitWeight_antitone r hjl))
      exact regularPositive_entry_eq_zero d r X k h d j l hlj
  let Z : harrisWittPositive d r := ⟨harrisWittLie d r M, ⟨M, hM, rfl⟩⟩
  refine ⟨Y, Z, ?_, Subtype.ext (leviComponent_eigen d r X _ h)⟩
  apply (τ).injective
  change τ X = τ ((Y : 𝔤) + (Z : 𝔤))
  rw [map_add]
  apply HarrisLieAlgebra.ext
  · change X.factor = X.factor + 0
    rw [add_zero]
  · funext i j l
    change (τ X).matrices i j l =
      (τ (leviComponent d r X)).matrices i j l + (τ (harrisWittLie d r M)).matrices i j l
    rw [leviComponent_entry]
    by_cases hi : i = d
    · subst i
      rw [harrisWittCoordinates_at_distinguished d r (harrisWittLie d r M),
        harrisWittProjection_wittLie]
      by_cases hjl : weight a b j = weight a b l
      · simp [M, hjl]
      · simp [M, hjl]
    · rw [harrisWittCoordinates_at_other d r (harrisWittLie d r M) i hi, harrisWittLie_matrices,
        Pi.single_eq_of_ne hi]
      simp [hi]

theorem exists_harrisWittCartanCenterProjection [Fintype I] :
    ∃ p : Subalgebra.center ℂ (U 𝔤) →ₐ[ℂ] Subalgebra.center ℂ (U 𝔱),
      p.Finite ∧ ∀ z : Subalgebra.center ℂ (U 𝔤),
        (z : U 𝔤) - Langlands.Algebra.LieEnvelopingEquiv.map (𝔱).incl
          (p z : U 𝔱) ∈ positiveRightIdeal H := by
  let : FiniteDimensional ℂ 𝔤 := (inferInstance : FiniteDimensional ℂ (ℂ × (I → Mat)))
  have hrange (X : 𝔤) : X ∈ Set.range (𝔱).incl ↔ ⁅H, X⁆ = 0 := by
    constructor
    · rintro ⟨Y, rfl⟩
      exact Y.2
    · intro h
      exact ⟨⟨X, h⟩, rfl⟩
  obtain ⟨p, hp⟩ := exists_centerProjection (𝔱).incl H
    (span_integral_harrisWittRegular_eigenvectors d r) Subtype.val_injective hrange
  refine ⟨p, ?_, hp⟩
  exact parabolicCenterProjectionFinite 𝔤 𝔱 (𝔱).incl H
    (harrisLieAlgebra_radical_eq_center (I := I) r)
    (span_integral_harrisWittRegular_eigenvectors d r) Subtype.val_injective hrange p hp

end Langlands.Shimura
