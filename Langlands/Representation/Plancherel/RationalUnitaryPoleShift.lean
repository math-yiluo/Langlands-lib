import Langlands.Representation.Plancherel.RationalUnitaryNormPoleClearing

/-! # Unitary root products under a positive real shift -/

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open CategoryTheory AlgebraicGeometry Topology
open Langlands.AlgebraicGeometry.PointTopology
open scoped NNReal CategoryTheory.MonObj BigOperators

namespace Langlands.Plancherel

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local instance poleShiftPointTopology : TopologicalSpace (GroupScheme.rationalPoints G) :=
  rationalPointTopology F G.X

local notation "Λ" => Additive (rationalDiscreteValuationImage G)
set_option quotPrecheck false in
local notation "R" => unramifiedRegularFunctions (fun a => (rationalNormCharacters G a).toMul)
set_option quotPrecheck false in
local notation "X" => unramifiedCharacters (fun a => (rationalNormCharacters G a).toMul)
set_option quotPrecheck false in
local notation "Xu" => unitaryUnramifiedCharacters (fun a => (rationalNormCharacters G a).toMul)

/-! ### Coordinates of an unramified character in an integral basis -/

/-- The values of an unramified character on an integral basis of the valuation image. -/
def unramifiedBasisCoordinates {n : ℕ} (B : Module.Basis (Fin n) ℤ Λ) (y : X) :
    Fin n → ℂˣ :=
  fun i => rationalImageUnramifiedDescend G y (B i).toMul

omit [LocallyOfFiniteType G.X.hom] in
theorem unramifiedBasisCoordinates_mul {n : ℕ} (B : Module.Basis (Fin n) ℤ Λ) (y x : X)
    (i : Fin n) :
    unramifiedBasisCoordinates G B (y * x) i =
      unramifiedBasisCoordinates G B y i * unramifiedBasisCoordinates G B x i := by
  obtain ⟨g, hg⟩ := rationalValuationImageProjection_surjective G (B i).toMul
  simp only [unramifiedBasisCoordinates, ← hg, rationalImageUnramifiedDescend_projection]
  rfl

omit [LocallyOfFiniteType G.X.hom] in
theorem norm_unramifiedBasisCoordinates_unitary {n : ℕ} (B : Module.Basis (Fin n) ℤ Λ)
    (u : Xu) (i : Fin n) :
    ‖((unramifiedBasisCoordinates G B (unitaryToUnramified G u) i : ℂˣ) : ℂ)‖ = 1 := by
  obtain ⟨g, hg⟩ := rationalValuationImageProjection_surjective G (B i).toMul
  simp only [unramifiedBasisCoordinates, ← hg, rationalImageUnramifiedDescend_projection]
  exact u.property.2 g

omit [LocallyOfFiniteType G.X.hom] in
/-- A character with positive real values has positive real coordinates. -/
theorem unramifiedBasisCoordinates_of_pos {n : ℕ} (B : Module.Basis (Fin n) ℤ Λ) (x : X)
    (hx : ∀ g, ∃ s : ℝ, 0 < s ∧ ((x.val g : ℂˣ) : ℂ) = s) (i : Fin n) :
    ∃ s : ℝ, 0 < s ∧ ((unramifiedBasisCoordinates G B x i : ℂˣ) : ℂ) = s := by
  obtain ⟨g, hg⟩ := rationalValuationImageProjection_surjective G (B i).toMul
  simp only [unramifiedBasisCoordinates, ← hg, rationalImageUnramifiedDescend_projection]
  exact hx g

/-- Laurent coordinates in an integral basis evaluate at every unramified character through
its basis coordinates. -/
theorem rationalUnramifiedBasisLaurentEquiv_val {n : ℕ} (B : Module.Basis (Fin n) ℤ Λ)
    (p : AddMonoidAlgebra ℂ (Fin n → ℤ)) (y : X) :
    (rationalUnramifiedBasisLaurentEquiv G B p).val y =
      finiteLaurentEvaluation (unramifiedBasisCoordinates G B y) p := by
  classical
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
      simp only [map_add, Subalgebra.coe_add, Pi.add_apply, hp, hq]
  | single m a =>
      let v : Λ := B.equivFun.symm m
      change (rationalCanonicalUnramifiedCoordinateAlgebraEquiv G
          (AddMonoidAlgebra.domCongr ℂ ℂ B.equivFun.symm.toAddEquiv
            (AddMonoidAlgebra.single m a))).val y = _
      rw [AddMonoidAlgebra.domCongr_single]
      change rationalImageCoordinateEvaluation G (AddMonoidAlgebra.single v a)
        (rationalImageUnramifiedDescend G y) = _
      rw [rationalImageCoordinateEvaluation_single, finiteLaurentEvaluation_single]
      congr 1
      have hv : v = ∑ i, m i • B i := by
        simp only [v, Module.Basis.equivFun_symm_apply]
      let φ : Λ →+ Additive ℂˣ :=
        (rationalImageUnramifiedDescend G y).toMonoidHom.toAdditive
      have hφ : φ v = ∑ i, m i • φ (B i) := by
        rw [hv, map_sum]
        exact Finset.sum_congr rfl (fun i _ => map_zsmul φ (m i) (B i))
      have hφ' := congrArg Additive.toMul hφ
      simp only [toMul_sum, toMul_zsmul] at hφ'
      change (((rationalImageUnramifiedDescend G y) v.toMul : ℂˣ) : ℂ) = _
      have h1 : (rationalImageUnramifiedDescend G y) v.toMul = Additive.toMul (φ v) := rfl
      rw [h1, hφ', Units.coe_prod]
      rfl

/-- The coordinate root takes the value `y(e₀) − a` at every unramified character. -/
theorem rationalUnramifiedBasisCoordinateRoot_val {n : ℕ}
    (B : Module.Basis (Fin (n + 1)) ℤ Λ) (a : ℂˣ) (y : X) :
    (rationalUnramifiedBasisCoordinateRoot G B a).val y =
      ((unramifiedBasisCoordinates G B y 0 : ℂˣ) : ℂ) - (a : ℂ) := by
  rw [rationalUnramifiedBasisCoordinateRoot, rationalUnramifiedBasisLaurentEquiv_val]
  have hc : unramifiedBasisCoordinates G B y =
      Fin.cons (unramifiedBasisCoordinates G B y 0)
        (Fin.tail (unramifiedBasisCoordinates G B y)) :=
    (Fin.cons_self_tail _).symm
  rw [hc, finiteLaurentCoordinateRoot_eval_cons, Fin.cons_zero]

/-! ### The shift inequality -/

/-- For unimodular `t`, `a` and real `s`, `s |t − a|² ≤ |s t − a|²`. -/
theorem mul_sq_norm_sub_le_sq_norm_smul_sub {t a : ℂ} (ht : ‖t‖ = 1) (ha : ‖a‖ = 1)
    (s : ℝ) : s * ‖t - a‖ ^ 2 ≤ ‖(s : ℂ) * t - a‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_sub]
  have ht2 : Complex.normSq t = 1 := by
    rw [Complex.normSq_eq_norm_sq, ht, one_pow]
  have ha2 : Complex.normSq a = 1 := by
    rw [Complex.normSq_eq_norm_sq, ha, one_pow]
  have hst : Complex.normSq ((s : ℂ) * t) = s ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, ht2]
    ring
  have hre : ((s : ℂ) * t * (starRingEnd ℂ) a).re = s * (t * (starRingEnd ℂ) a).re := by
    rw [mul_assoc, Complex.re_ofReal_mul]
  rw [ht2, ha2, hst, hre]
  nlinarith [sq_nonneg (s - 1)]

/-- The root factor `|t − a|` is bounded by `s^{-1/2} |s t − a|`. -/
theorem norm_sub_le_shift {t a : ℂ} (ht : ‖t‖ = 1) (ha : ‖a‖ = 1) {s : ℝ} (hs : 0 < s) :
    ‖t - a‖ ≤ (Real.sqrt s)⁻¹ * ‖(s : ℂ) * t - a‖ := by
  have hsq := mul_sq_norm_sub_le_sq_norm_smul_sub ht ha s
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  rw [inv_mul_eq_div, le_div_iff₀ hss]
  have h1 : (‖t - a‖ * Real.sqrt s) ^ 2 ≤ ‖(s : ℂ) * t - a‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hs.le, mul_comm]
    exact hsq
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h1

/-- The shift constant of a list of unitary basis poles at a character `x`: the product of
`|x(e₀)|^{-1/2}` over the roots, with multiplicity. -/
def rationalUnitaryPoleShiftConstant (qs : List (RationalUnitaryBasisPole G)) (x : X) : ℝ :=
  (qs.map fun r =>
    (Real.sqrt ‖((unramifiedBasisCoordinates G r.basis x 0 : ℂˣ) : ℂ)‖)⁻¹ ^ r.multiplicity).prod

omit [LocallyOfFiniteType G.X.hom] in
theorem rationalUnitaryPoleShiftConstant_nonneg (qs : List (RationalUnitaryBasisPole G))
    (x : X) : 0 ≤ rationalUnitaryPoleShiftConstant G qs x := by
  unfold rationalUnitaryPoleShiftConstant
  apply List.prod_nonneg
  intro x hx
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
  positivity

/-- **The shift bound.** Let `x` be an unramified character with positive real values. At
every unitary parameter `u`, the root product `Q` of a list of unitary basis poles satisfies
`|Q(u)| ≤ c(x) |Q(u x)|`, where `c(x)` is the shift constant. -/
theorem norm_rationalUnitaryPoleProduct_le_shift (qs : List (RationalUnitaryBasisPole G))
    (u : Xu) (x : X) (hx : ∀ g, ∃ s : ℝ, 0 < s ∧ ((x.val g : ℂˣ) : ℂ) = s) :
    ‖(rationalUnitaryPoleProduct G qs).val (unitaryToUnramified G u)‖ ≤
      rationalUnitaryPoleShiftConstant G qs x *
        ‖(rationalUnitaryPoleProduct G qs).val (unitaryToUnramified G u * x)‖ := by
  induction qs with
  | nil =>
      simp [rationalUnitaryPoleProduct, rationalUnitaryPoleShiftConstant]
  | cons r rs ih =>
      have hprod (y : X) : (rationalUnitaryPoleProduct G (r :: rs)).val y =
          (r.factor G).val y * (rationalUnitaryPoleProduct G rs).val y := by
        simp [rationalUnitaryPoleProduct]
      have hconst : rationalUnitaryPoleShiftConstant G (r :: rs) x =
          (Real.sqrt ‖((unramifiedBasisCoordinates G r.basis x 0 : ℂˣ) : ℂ)‖)⁻¹ ^
            r.multiplicity * rationalUnitaryPoleShiftConstant G rs x := by
        simp [rationalUnitaryPoleShiftConstant]
      -- the single factor
      obtain ⟨s, hs, hsx⟩ := unramifiedBasisCoordinates_of_pos G r.basis x hx 0
      set t : ℂ := ((unramifiedBasisCoordinates G r.basis (unitaryToUnramified G u) 0 : ℂˣ) : ℂ)
      have ht : ‖t‖ = 1 := norm_unramifiedBasisCoordinates_unitary G r.basis u 0
      have ha : ‖((Circle.toUnits r.value : ℂˣ) : ℂ)‖ = 1 := by
        simp
      have hroot (y : X) : (r.factor G).val y =
          ((rationalUnramifiedBasisCoordinateRoot G r.basis (Circle.toUnits r.value)).val y) ^
            r.multiplicity := by
        simp [RationalUnitaryBasisPole.factor]
      have hcoord : ((unramifiedBasisCoordinates G r.basis (unitaryToUnramified G u * x) 0 :
          ℂˣ) : ℂ) = (s : ℂ) * t := by
        rw [unramifiedBasisCoordinates_mul, Units.val_mul, hsx, mul_comm]
      have hfac : ‖(r.factor G).val (unitaryToUnramified G u)‖ ≤
          (Real.sqrt ‖((unramifiedBasisCoordinates G r.basis x 0 : ℂˣ) : ℂ)‖)⁻¹ ^
            r.multiplicity * ‖(r.factor G).val (unitaryToUnramified G u * x)‖ := by
        rw [hroot, hroot, rationalUnramifiedBasisCoordinateRoot_val,
          rationalUnramifiedBasisCoordinateRoot_val, hcoord, hsx, norm_pow, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg hs.le, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_shift ht ha hs) _
      rw [hprod, hprod, hconst, norm_mul, norm_mul]
      calc ‖(r.factor G).val (unitaryToUnramified G u)‖ *
            ‖(rationalUnitaryPoleProduct G rs).val (unitaryToUnramified G u)‖ ≤
          ((Real.sqrt ‖((unramifiedBasisCoordinates G r.basis x 0 : ℂˣ) : ℂ)‖)⁻¹ ^
              r.multiplicity * ‖(r.factor G).val (unitaryToUnramified G u * x)‖) *
            (rationalUnitaryPoleShiftConstant G rs x *
              ‖(rationalUnitaryPoleProduct G rs).val (unitaryToUnramified G u * x)‖) :=
          mul_le_mul hfac ih (norm_nonneg _) (by positivity)
        _ = _ := by ring

omit [LocallyOfFiniteType G.X.hom] in
theorem continuous_unramifiedBasisCoordinates {n : ℕ} (B : Module.Basis (Fin n) ℤ Λ)
    (i : Fin n) : Continuous (fun x : X => ((unramifiedBasisCoordinates G B x i : ℂˣ) : ℂ)) := by
  obtain ⟨g, hg⟩ := rationalValuationImageProjection_surjective G (B i).toMul
  simp only [unramifiedBasisCoordinates, ← hg, rationalImageUnramifiedDescend_projection]
  exact Units.continuous_val.comp ((continuous_eval_const g).comp continuous_subtype_val)

omit [LocallyOfFiniteType G.X.hom] in
/-- The shift constant depends continuously on the character. -/
theorem continuous_rationalUnitaryPoleShiftConstant (qs : List (RationalUnitaryBasisPole G)) :
    Continuous (rationalUnitaryPoleShiftConstant G qs) := by
  unfold rationalUnitaryPoleShiftConstant
  induction qs with
  | nil => simpa using continuous_const
  | cons r rs ih =>
      simp only [List.map_cons, List.prod_cons]
      refine Continuous.mul (Continuous.pow ?_ _) ih
      refine Continuous.inv₀ (Real.continuous_sqrt.comp
        (continuous_unramifiedBasisCoordinates G r.basis 0).norm) fun x => ?_
      exact (Real.sqrt_pos.mpr (norm_pos_iff.mpr (Units.ne_zero _))).ne'

omit [LocallyOfFiniteType G.X.hom] in
/-- The trivial character has all coordinates `1`. -/
theorem unramifiedBasisCoordinates_one {n : ℕ} (B : Module.Basis (Fin n) ℤ Λ) (i : Fin n) :
    unramifiedBasisCoordinates G B 1 i = 1 := by
  obtain ⟨g, hg⟩ := rationalValuationImageProjection_surjective G (B i).toMul
  simp only [unramifiedBasisCoordinates, ← hg, rationalImageUnramifiedDescend_projection]
  rfl

omit [LocallyOfFiniteType G.X.hom] in
/-- The shift constant of the trivial character is `1`. -/
theorem rationalUnitaryPoleShiftConstant_one (qs : List (RationalUnitaryBasisPole G)) :
    rationalUnitaryPoleShiftConstant G qs 1 = 1 := by
  unfold rationalUnitaryPoleShiftConstant
  apply List.prod_eq_one
  intro c hc
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hc
  simp only [unramifiedBasisCoordinates_one, Units.val_one, norm_one, Real.sqrt_one, inv_one,
    one_pow]

end Langlands.Plancherel
