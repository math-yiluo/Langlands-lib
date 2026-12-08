import Langlands.Shimura.Unitary.UnitarySphericalFundamentalLemma
import Langlands.Shimura.Unitary.UnitaryChartValuation

/-! # The norm of linear Iwasawa exponents

See `UnitaryBaseChangeNorm.md`.
-/

noncomputable section

open NumberField IsDedekindDomain.HeightOneSpectrum

set_option autoImplicit false

namespace Langlands.Shimura.UnitaryFundamentalLemma

open CentralSimpleUnitaryData KottwitzUnramified Langlands.Global
open Langlands.Global.AdelicFunctoriality (FinitePlacesAbove)

variable {E K : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] {n p : ℕ} [Fact p.Prime]

local notation "vₚ" => rationalPrimePlace p

/-- The matrix exponents of a unitary cocharacter determine it. -/
def unitaryExponentHom :
    unitaryCocharacters E K vₚ n →+ Exponents K n p where
  toFun m := m.1.1.1
  map_zero' := rfl
  map_add' _ _ := rfl

omit [NumberField E] in
theorem unitaryExponentHom_injective :
    Function.Injective (unitaryExponentHom (E := E) (K := K) (n := n) (p := p)) := by
  intro m m' h
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext h (m.2.trans m'.2.symm)

variable (E) in
/-- The norm on exponent tuples takes values in the unitary cocharacter lattice. -/
def normExponentHom : Exponents K n p →+ unitaryCocharacters E K vₚ n where
  toFun b :=
    ⟨⟨(normExponents E b, 0), by
        intro w k
        change normExponents E b w k + normExponents E b (placeConj (E := E) vₚ w) (Fin.rev k) = 0
        simp only [normExponents, placeConj_placeConj, Fin.rev_rev]
        ring⟩, rfl⟩
  map_zero' := by
    apply unitaryExponentHom_injective
    funext w k
    simp [unitaryExponentHom, normExponents]
  map_add' b b' := by
    apply unitaryExponentHom_injective
    funext w k
    change normExponents E (b + b') w k = normExponents E b w k + normExponents E b' w k
    simp only [normExponents, Pi.add_apply]
    ring

omit [NumberField E] in
theorem unitaryExponentHom_normExponentHom (b : Exponents K n p) :
    unitaryExponentHom (normExponentHom E b) = normExponents E b := rfl

/-- Permute the coordinates independently at each place of the linear group. -/
def linearWeylAct (s : FinitePlacesAbove K vₚ → Equiv.Perm (Fin n)) :
    Exponents K n p ≃+ Exponents K n p where
  toFun b w k := b w ((s w)⁻¹ k)
  invFun b w k := b w (s w k)
  left_inv b := by funext w k; simp
  right_inv b := by funext w k; simp
  map_add' _ _ := rfl

omit [NumberField E] in
theorem normExponents_linearWeylAct (s : localWeylGroup E K vₚ n) (b : Exponents K n p) :
    normExponents E (linearWeylAct s.1 b) = linearWeylAct s.1 (normExponents E b) := by
  funext w k
  change b w ((s.1 w)⁻¹ k) -
      b (placeConj (E := E) vₚ w) ((s.1 (placeConj (E := E) vₚ w))⁻¹ (Fin.rev k)) =
    b w ((s.1 w)⁻¹ k) - b (placeConj (E := E) vₚ w) (Fin.rev ((s.1 w)⁻¹ k))
  have hs : ((s.1 (placeConj (E := E) vₚ w))⁻¹ (Fin.rev k)) =
      Fin.rev ((s.1 w)⁻¹ k) :=
    (localWeylGroup E K vₚ n).inv_mem s.2 w k
  rw [hs]

omit [IsTotallyComplex K] in
theorem rhoPairing_add (a b : Exponents K n p) :
    rhoPairing (a + b) = rhoPairing a + rhoPairing b := by
  simp only [rhoPairing, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

omit [IsTotallyComplex K] in
theorem rhoPairing_zero : rhoPairing (0 : Exponents K n p) = 0 := by
  simp [rhoPairing]

private theorem sum_pairing_conj (b : Exponents K n p) (w : FinitePlacesAbove K vₚ) :
    ∑ k : Fin n, (inertiaDegree w : ℤ) * b (placeConj (E := E) vₚ w) (Fin.rev k) *
        ((n : ℤ) - 1 - 2 * (k : ℤ)) =
      -∑ k : Fin n, (inertiaDegree (placeConj (E := E) vₚ w) : ℤ) *
        b (placeConj (E := E) vₚ w) k * ((n : ℤ) - 1 - 2 * (k : ℤ)) := by
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
  simp only [Fin.revPerm_apply, inertiaDegree_placeConj, rev_val_cast]
  ring

/-- The norm doubles the pairing used to normalize the two Satake transforms. -/
theorem rhoPairing_normExponents (b : Exponents K n p) :
    rhoPairing (normExponents E b) = 2 * rhoPairing b := by
  let e : Equiv.Perm (FinitePlacesAbove K vₚ) :=
    Function.Involutive.toPerm (placeConj (E := E) vₚ) (placeConj_placeConj vₚ)
  let c (k : Fin n) : ℤ := (n : ℤ) - 1 - 2 * (k : ℤ)
  have h (w : FinitePlacesAbove K vₚ) (k : Fin n) :
      (inertiaDegree w : ℤ) * normExponents E b w k * c k =
        (inertiaDegree w : ℤ) * b w k * c k -
          (inertiaDegree w : ℤ) * b (e w) (Fin.rev k) * c k := by
    rw [normExponents, mul_sub (inertiaDegree w : ℤ), sub_mul]
    rfl
  have hc (w : FinitePlacesAbove K vₚ) :
      ∑ k : Fin n, (inertiaDegree w : ℤ) * b (e w) (Fin.rev k) * c k =
        -∑ k : Fin n, (inertiaDegree (e w) : ℤ) * b (e w) k * c k :=
    sum_pairing_conj b w
  unfold rhoPairing
  change (∑ w, ∑ k, (inertiaDegree w : ℤ) * normExponents E b w k * c k) =
    2 * ∑ w, ∑ k, (inertiaDegree w : ℤ) * b w k * c k
  simp only [h, Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun w _ => hc w, Finset.sum_neg_distrib,
    Equiv.sum_comp e (fun w => ∑ k, (inertiaDegree w : ℤ) * b w k * c k)]
  ring

/-- At an exponent in the norm image the unitary and linear normalization factors agree. -/
theorem unitarySatakeWeight_normExponents (b : Exponents K n p) :
    (Real.sqrt (Real.sqrt (p : ℝ)) : ℂ) ^ (-rhoPairing (normExponents E b)) =
      (Real.sqrt (p : ℝ) : ℂ) ^ (-rhoPairing b) := by
  rw [rhoPairing_normExponents, ← mul_neg, zpow_mul]
  congr 1
  change (Real.sqrt (Real.sqrt (p : ℝ)) : ℂ) ^ ((2 : ℕ) : ℤ) = _
  rw [zpow_natCast, ← Complex.ofReal_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]

end Langlands.Shimura.UnitaryFundamentalLemma
