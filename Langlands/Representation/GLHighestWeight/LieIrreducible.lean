import Langlands.Representation.GLHighestWeight.LieSpan
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Algebra.Rat

/-!
# Irreducibility of the Lie span

The Lie span `lieSpan ℚ e` is finite-dimensional; its basis `basisPoly e` has an invertible
Fischer Gram matrix `gram e`, because the Fischer form is positive definite over `ℚ`. Over every
field `L` of characteristic zero the Lie span `lieSpan L e` is spanned by the images of the basis
(`span_basisPoly_eq_lieSpan`), the Fischer form is nondegenerate on it, and it is an irreducible
module for the derivations `D_Z` (`lieSpan_irreducible`).
-/

noncomputable section

open MvPolynomial

set_option autoImplicit false

namespace Langlands.Representation.GLHighestWeight

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (e : I → Fin n → ℕ)

omit [Fintype I] [DecidableEq I] in
private theorem weight_one_cast (α : Var I n →₀ ℕ) :
    Finsupp.weight (colWeight (fun (_ : I) (_ : Fin n) => (1 : ℤ))) α =
      ((Finsupp.weight (fun _ : Var I n => (1 : ℕ)) α : ℕ) : ℤ) := by
  simp [Finsupp.weight_apply, colWeight, Finsupp.sum]

/-- The Lie span over `ℚ` is finite-dimensional. -/
instance finiteDimensional_lieSpan : FiniteDimensional ℚ (lieSpan ℚ e) := by
  have hle : lieSpan ℚ e ≤
      weightedHomogeneousSubmodule ℚ (fun _ : Var I n => (1 : ℕ)) (hwDegree e).toNat := by
    intro p hp
    rw [mem_weightedHomogeneousSubmodule]
    intro α hα
    have h := isWeightedHomogeneous_of_mem_lieSpan ℚ e hp hα
    rw [weight_one_cast] at h
    omega
  have hfg := weightedHomogeneousSubmodule_fg ℚ (fun _ : Var I n => (1 : ℕ)) (fun _ => one_ne_zero)
    (hwDegree e).toNat
  have : FiniteDimensional ℚ
      (weightedHomogeneousSubmodule ℚ (fun _ : Var I n => (1 : ℕ)) (hwDegree e).toNat) :=
    Module.Finite.iff_fg.mpr hfg
  exact Submodule.finiteDimensional_of_le hle

/-- The dimension of the Lie span. -/
def hwDim : ℕ := Module.finrank ℚ (lieSpan ℚ e)

/-- A basis of the Lie span over `ℚ`, as polynomials. -/
def basisPoly (j : Fin (hwDim e)) : MvPolynomial (Var I n) ℚ :=
  (Module.finBasis ℚ (lieSpan ℚ e) j : MvPolynomial (Var I n) ℚ)

theorem basisPoly_mem (j : Fin (hwDim e)) : basisPoly e j ∈ lieSpan ℚ e :=
  (Module.finBasis ℚ (lieSpan ℚ e) j).2

theorem span_basisPoly : Submodule.span ℚ (Set.range (basisPoly e)) = lieSpan ℚ e := by
  have h := (Module.finBasis ℚ (lieSpan ℚ e)).span_eq
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact basisPoly_mem e j
  · intro p hp
    have hp' : (⟨p, hp⟩ : lieSpan ℚ e) ∈ Submodule.span ℚ (Set.range (Module.finBasis ℚ _)) := by
      rw [h]; trivial
    have := Submodule.apply_mem_span_image_iff_mem_span (f := (lieSpan ℚ e).subtype)
      Subtype.val_injective |>.mpr hp'
    rw [← Set.range_comp] at this
    exact this

theorem linearIndependent_basisPoly : LinearIndependent ℚ (basisPoly e) :=
  (Module.finBasis ℚ (lieSpan ℚ e)).linearIndependent.map' (lieSpan ℚ e).subtype
    (Submodule.ker_subtype _)

/-- The Fischer Gram matrix of the basis. -/
def gram : Matrix (Fin (hwDim e)) (Fin (hwDim e)) ℚ :=
  Matrix.of fun j k => fischer (basisPoly e j) (basisPoly e k)

theorem fischer_sum_basisPoly (c : Fin (hwDim e) → ℚ) (k : Fin (hwDim e)) :
    fischer (∑ j, c j • basisPoly e j) (basisPoly e k) = Matrix.vecMul c (gram e) k := by
  simp only [fischer_sum_left, fischer_smul_left]
  simp [Matrix.vecMul, dotProduct, gram]

theorem isUnit_gram : IsUnit (gram e) := by
  rw [← Matrix.vecMul_injective_iff_isUnit]
  intro c c' hcc'
  have hcc'' : Matrix.vecMul c (gram e) = Matrix.vecMul c' (gram e) := hcc'
  have hv : Matrix.vecMul (c - c') (gram e) = 0 := by
    rw [Matrix.sub_vecMul, hcc'', sub_self]
  have hq : fischer (∑ j, (c - c') j • basisPoly e j) (∑ k, (c - c') k • basisPoly e k) = 0 := by
    rw [fischer_sum_right]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [fischer_smul_right, fischer_sum_basisPoly, hv, Pi.zero_apply, mul_zero]
  have h0 := eq_zero_of_fischer_self _ hq
  have hv0 := Fintype.linearIndependent_iff.mp (linearIndependent_basisPoly e) (c - c') h0
  rw [← sub_eq_zero]
  funext j
  exact hv0 j

section Coefficients

variable (S : Type*) [CommRing S] [Algebra ℚ S]

/-- The basis polynomials with coefficients in `S`. -/
def basisPolyS (j : Fin (hwDim e)) : MvPolynomial (Var I n) S :=
  map (algebraMap ℚ S) (basisPoly e j)

theorem fischer_basisPolyS (j k : Fin (hwDim e)) :
    fischer (basisPolyS e S j) (basisPolyS e S k) = algebraMap ℚ S (gram e j k) :=
  fischer_map _ _ _

/-- The Gram matrix with entries in `S`. -/
def gramS : Matrix (Fin (hwDim e)) (Fin (hwDim e)) S := (gram e).map (algebraMap ℚ S)

theorem isUnit_gramS : IsUnit (gramS e S) :=
  (isUnit_gram e).map (algebraMap ℚ S).mapMatrix

theorem fischer_sum_basisPolyS (c : Fin (hwDim e) → S) (k : Fin (hwDim e)) :
    fischer (∑ j, c j • basisPolyS e S j) (basisPolyS e S k) = Matrix.vecMul c (gramS e S) k := by
  simp only [fischer_sum_left, fischer_smul_left, fischer_basisPolyS]
  simp [Matrix.vecMul, dotProduct, gramS]

/-- Coordinates in the basis, computed with the Fischer form and the inverse Gram matrix. -/
def coord (q : MvPolynomial (Var I n) S) : Fin (hwDim e) → S :=
  Matrix.vecMul (fun k => fischer q (basisPolyS e S k)) ((gram e)⁻¹.map (algebraMap ℚ S))

theorem gramS_mul_inv : gramS e S * (gram e)⁻¹.map (algebraMap ℚ S) = 1 := by
  rw [gramS, ← Matrix.map_mul, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gram e)), Matrix.map_one _ (map_zero _)
    (map_one _)]

theorem coord_sum (c : Fin (hwDim e) → S) : coord e S (∑ j, c j • basisPolyS e S j) = c := by
  have h : (fun k => fischer (∑ j, c j • basisPolyS e S j) (basisPolyS e S k)) =
      Matrix.vecMul c (gramS e S) := funext (fischer_sum_basisPolyS e S c)
  rw [coord, h, Matrix.vecMul_vecMul, gramS_mul_inv, Matrix.vecMul_one]

theorem linearIndependent_basisPolyS : LinearIndependent S (basisPolyS e S) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h := coord_sum e S c
  rw [hc] at h
  intro j
  rw [← h]
  simp only [coord, fischer_zero_left]
  rw [show (fun _ : Fin (hwDim e) => (0 : S)) = 0 from rfl, Matrix.zero_vecMul]
  rfl

end Coefficients

section Field

variable (L : Type*) [Field L] [CharZero L]

omit [Fintype I] in
theorem map_unit (i : I) (a b : Fin n) :
    (fun j => ((unit i a b : I → Matrix (Fin n) (Fin n) ℚ) j).map (algebraMap ℚ L)) =
      unit i a b := by
  classical
  funext j r c
  by_cases hj : j = i
  · subst hj
    simp only [unit, Pi.single_eq_same, Matrix.map_apply, Matrix.single_apply]
    split_ifs <;> simp
  · simp [unit, hj]

omit [DecidableEq I] in
theorem map_mem_lieSpan {p : MvPolynomial (Var I n) ℚ} (hp : p ∈ lieSpan ℚ e) :
    map (algebraMap ℚ L) p ∈ lieSpan L e := by
  let N : Submodule ℚ (MvPolynomial (Var I n) ℚ) :=
    { carrier := {p | map (algebraMap ℚ L) p ∈ lieSpan L e}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢; exact add_mem hx hy
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [MvPolynomial.smul_eq_C_mul, map_mul, map_C, ← MvPolynomial.smul_eq_C_mul]
        exact Submodule.smul_mem _ _ hx }
  have hle : lieSpan ℚ e ≤ N := by
    refine lieSpan_le ?_ ?_
    · show map (algebraMap ℚ L) (hwPoly ℚ e) ∈ lieSpan L e
      rw [map_hwPoly]
      exact hwPoly_mem_lieSpan L e
    · intro Z q hq
      show map (algebraMap ℚ L) (der Z q) ∈ lieSpan L e
      rw [map_der]
      exact isDerStable_lieSpan L e _ _ hq
  exact hle hp

theorem map_mem_span_basisPolyS {p : MvPolynomial (Var I n) ℚ} (hp : p ∈ lieSpan ℚ e) :
    map (algebraMap ℚ L) p ∈ Submodule.span L (Set.range (basisPolyS e L)) := by
  rw [← span_basisPoly, Submodule.mem_span_range_iff_exists_fun] at hp
  obtain ⟨a, rfl⟩ := hp
  rw [map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [MvPolynomial.smul_eq_C_mul, map_mul, map_C, ← MvPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Over a field of characteristic zero, the Lie span is spanned by the basis polynomials. -/
theorem span_basisPoly_eq_lieSpan :
    Submodule.span L (Set.range (basisPolyS e L)) = lieSpan L e := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact map_mem_lieSpan e L (basisPoly_mem e j)
  · refine lieSpan_le ?_ ?_
    · rw [← map_hwPoly (algebraMap ℚ L)]
      exact map_mem_span_basisPolyS e L (hwPoly_mem_lieSpan ℚ e)
    · intro Z q hq
      induction hq using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        rw [der_eq_sum_unit, derivation_sum_apply]
        refine Submodule.sum_mem _ fun v _ => ?_
        rw [Derivation.smul_apply]
        refine Submodule.smul_mem _ _ ?_
        rw [basisPolyS, ← map_unit L v.1 v.2.1 v.2.2, ← map_der]
        exact map_mem_span_basisPolyS e L (isDerStable_lieSpan ℚ e _ _ (basisPoly_mem e j))
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx => rw [Derivation.map_smul]; exact Submodule.smul_mem _ _ hx

/-- The Fischer form is nondegenerate on the Lie span. -/
theorem eq_zero_of_fischer_lieSpan {u : MvPolynomial (Var I n) L} (hu : u ∈ lieSpan L e)
    (h : ∀ w ∈ lieSpan L e, fischer u w = 0) : u = 0 := by
  rw [← span_basisPoly_eq_lieSpan, Submodule.mem_span_range_iff_exists_fun] at hu
  obtain ⟨c, rfl⟩ := hu
  have hc : coord e L (∑ j, c j • basisPolyS e L j) = 0 := by
    funext j
    simp only [coord]
    have : (fun k => fischer (∑ j, c j • basisPolyS e L j) (basisPolyS e L k)) = 0 := by
      funext k
      exact h _ (map_mem_lieSpan e L (basisPoly_mem e k))
    rw [this, Matrix.zero_vecMul]
  rw [coord_sum] at hc
  simp [hc]

/-- **Irreducibility.** Over a field of characteristic zero, every subspace of the Lie span
stable under all the derivations `D_Z` is zero or the whole Lie span. -/
theorem lieSpan_irreducible {M : Submodule L (MvPolynomial (Var I n) L)}
    (hMN : M ≤ lieSpan L e) (hM : IsDerStable L M) : M = ⊥ ∨ M = lieSpan L e := by
  classical
  by_cases hf : hwPoly L e ∈ M
  · exact Or.inr (le_antisymm hMN (lieSpan_le hf hM))
  · left
    -- the top height component of every element of `M` vanishes
    have htop : ∀ m ∈ M, fischer m (hwPoly L e) = 0 := by
      intro m hm
      have h1 := component_mem_of_isDerStable e hMN hM hm
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (component_mem_span_of_mem_lieSpan L e (hMN hm))
      have hc0 : weightedHomogeneousComponent (colWeight heightWeight) (hwHeight e) m = 0 := by
        by_cases h : c = 0
        · rw [← hc, h, zero_smul]
        · exfalso
          apply hf
          have := Submodule.smul_mem M c⁻¹ (hc ▸ h1)
          rwa [smul_smul, inv_mul_cancel₀ h, one_smul] at this
      have heq : fischer m (hwPoly L e) =
          fischer (weightedHomogeneousComponent (colWeight heightWeight) (hwHeight e) m)
            (hwPoly L e) := by
        rw [fischer_eq_sum' (le_refl (hwPoly L e).support),
          fischer_eq_sum' (le_refl (hwPoly L e).support)]
        refine Finset.sum_congr rfl fun α hα => ?_
        simp only [coeff_weightedHomogeneousComponent,
          (isWeightedHomogeneous_hwPoly_height L e) (mem_support_iff.mp hα), ↓reduceIte]
      rw [heq, hc0, fischer_zero_left]
    let R : Submodule L (MvPolynomial (Var I n) L) :=
      { carrier := {w | w ∈ lieSpan L e ∧ ∀ m ∈ M, fischer m w = 0}
        add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, fun m hm => by
          rw [fischer_add_right, hx.2 m hm, hy.2 m hm, add_zero]⟩
        zero_mem' := ⟨zero_mem _, fun m _ => fischer_zero_right m⟩
        smul_mem' := fun c x hx => ⟨Submodule.smul_mem _ c hx.1, fun m hm => by
          rw [fischer_smul_right, hx.2 m hm, mul_zero]⟩ }
    have hR : lieSpan L e ≤ R := by
      refine lieSpan_le ⟨hwPoly_mem_lieSpan L e, htop⟩ ?_
      intro Z w hw
      refine ⟨isDerStable_lieSpan L e Z w hw.1, fun m hm => ?_⟩
      have hT := fischer_der (fun i => (Z i).transpose) m w
      simp only [Matrix.transpose_transpose] at hT
      rw [← hT]
      exact hw.2 _ (hM _ m hm)
    rw [eq_bot_iff]
    intro m hm
    rw [Submodule.mem_bot]
    refine eq_zero_of_fischer_lieSpan e L (hMN hm) fun w hw => ?_
    exact (hR hw).2 m hm

end Field

end Langlands.Representation.GLHighestWeight
