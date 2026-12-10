import Langlands.Algebra.HarishChandra.RootChartConjugation
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Derivation

/-! # Infinitesimal invariance of the polynomial obtained from a Cartan chart -/

namespace Langlands.Algebra.HarishChandra.LieRootChart.Data

open RootExponentialChart GenericRootArc RootArcLocalization
open scoped Matrix

noncomputable section

variable {k L ι : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [Fintype ι] [DecidableEq ι] (C : Data k L ι)

local notation "U" => MvPolynomial ι k

/-- The derivative of polynomial functions in the direction of the adjoint
vector field of `x`. -/
def adjointDerivation (x : L) : Derivation k U U :=
  MvPolynomial.mkDerivation k fun i =>
    ∑ j, MvPolynomial.C (adjointMatrix C.basis x i j) * MvPolynomial.X j

private def arcEval {S : Type*} [CommRing S] (roots : List ι) (f : U →+* S) :
    U →+* PowerSeries S :=
  MvPolynomial.eval₂Hom (PowerSeries.C.comp (f.comp MvPolynomial.C)) (arc roots f)

omit [CharZero k] [Fintype ι] in
private theorem arcEval_injective {S : Type*} [CommRing S] (roots : List ι)
    (f : U →+* S) (hf : Function.Injective f) :
    Function.Injective (arcEval roots f) := by
  let e : U →+* Polynomial S := MvPolynomial.eval₂Hom
    (Polynomial.C.comp (f.comp MvPolynomial.C)) fun i =>
      Polynomial.X ^ transverseWeight roots i * Polynomial.C (f (MvPolynomial.X i))
  have he : Polynomial.coeToPowerSeries.ringHom.comp e = arcEval roots f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [e, arcEval, Polynomial.coe_C]
    · intro i
      simp [e, arcEval, arc, Polynomial.coe_X, Polynomial.coe_C]
      exact mul_comm _ _
  have h₁ : (Polynomial.evalRingHom 1).comp e = f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [e, Polynomial.evalRingHom]
    · intro i
      simp [e, Polynomial.evalRingHom]
  rw [← he]
  apply Function.Injective.comp (Polynomial.coe_injective S)
  intro p q hpq
  apply hf
  rw [← h₁]
  exact congrArg (Polynomial.evalRingHom 1) hpq

omit [CharZero k] [LieRing L] [LieAlgebra k L] [Fintype ι] [DecidableEq ι] in
private def perturbation {B : Type*} [CommRing B] (e : U →+* B) (D : Derivation k U U)
    (δ : B) (hδ : δ ^ 2 = 0) : U →+* B where
  toFun p := e p + δ * e (D p)
  map_zero' := by simp
  map_one' := by simp
  map_add' p q := by simp only [map_add, mul_add, add_add_add_comm]
  map_mul' p q := by
    rw [D.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]
    calc
      _ = e p * e q + δ * (e p * e (D q) + e q * e (D p)) +
          δ ^ 2 * (e (D p) * e (D q)) := by rw [hδ, zero_mul, add_zero]
      _ = _ := by ring

variable {S : Type*} [CommRing S] [Algebra (MvPolynomial ι k) S] [Algebra ℚ S]
  [IsLocalization.Away (denominator C.matrix C.roots C.roots) S]
  {V : Type*} [AddCommGroup V] [Module k V]

local notation "f" => algebraMap (MvPolynomial ι k) S

omit [CharZero k] [Algebra ℚ S] in
private theorem localization_injective (C : Data k L ι)
    [IsLocalization.Away (denominator C.matrix C.roots C.roots) S] :
    Function.Injective f :=
  IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors
    (denominator_ne_zero C.matrix C.roots C.roots (fun _ hi => C.prime_rootFactor hi)))

/-- A polynomial agreeing generically with pullback through the full Cartan
chart is annihilated by every adjoint derivation. -/
theorem adjointDerivation_eq_zero
    (τ : L →ₗ[k] V) (hτ : ∀ x y : L, τ ⁅x, y⁆ = 0)
    (hsep : ∀ x : L, (∀ y : L, ⁅x, y⁆ = 0) → τ x = 0 → x = 0)
    (q Q : U) {z : ι → PowerSeries S}
    (hz : Solves (matrices C.matrix f) C.exponent C.roots (base C.roots f) (arc C.roots f) z)
    (hQ : Q.eval₂ (PowerSeries.C.comp ((f).comp MvPolynomial.C)) (arc C.roots f) =
      sliceValue C.roots f q C.roots z)
    (x : L) : C.adjointDerivation x Q = 0 := by
  let A := DualNumber S
  let a := algebraMap S A
  let : Algebra k A := Algebra.compHom A ((f).comp MvPolynomial.C)
  let : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ S)
  let y := PowerSeries.map a ∘ arc C.roots f
  have hya : y = arc C.roots (a.comp f) := map_arc _ _ a
  have hy : PowerSeries.constantCoeff ∘ y = base C.roots (a.comp f) := by
    rw [hya]
    funext i
    exact constantCoeff_arc _ _ _
  have hu (i : ι) (hi : i ∈ C.roots) :
      IsUnit (C.weightValue i (PowerSeries.constantCoeff ∘ y)) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := S)
      (denominator C.matrix C.roots C.roots)
    rw [denominator, map_prod] at h
    have hi' := (IsUnit.prod_iff.mp h i (List.mem_toFinset.mpr hi)).map a
    rw [← RingHom.comp_apply, C.map_rootFactor _ rfl hi, ← hy] at hi'
    exact (IsUnit.neg_iff _).mp hi'
  let B := PowerSeries A
  let ε : A := DualNumber.eps
  let δ : B := PowerSeries.C ε * PowerSeries.X
  have hδ : δ ^ 2 = 0 := by
    rw [show δ = PowerSeries.C ε * PowerSeries.X from rfl, mul_pow, ← map_pow,
      show ε ^ 2 = 0 from DualNumber.eps_pow_two, map_zero, zero_mul]
  have hδ₀ : PowerSeries.constantCoeff δ = 0 := by simp [δ]
  let j := arcEval C.roots f
  let e := (PowerSeries.map a).comp j
  let D := C.adjointDerivation x
  let g := perturbation e D δ hδ
  have heC (c : k) : e (MvPolynomial.C c) = algebraMap k B c := by
    simp only [e, RingHom.comp_apply, j, arcEval, MvPolynomial.eval₂Hom_C, PowerSeries.map_C]
    rw [show algebraMap k B c = PowerSeries.C (algebraMap k A c)
      from PowerSeries.algebraMap_apply]
    rfl
  have heX (i : ι) : e (MvPolynomial.X i) = y i := by
    change PowerSeries.map a (j (MvPolynomial.X i)) = PowerSeries.map a (arc C.roots f i)
    simp only [j, arcEval, MvPolynomial.eval₂Hom_X']
  have he : MvPolynomial.eval₂Hom (algebraMap k B) y = e :=
    MvPolynomial.ringHom_ext (fun c => (MvPolynomial.eval₂Hom_C _ _ _).trans (heC c).symm)
      (fun i => (MvPolynomial.eval₂Hom_X' _ _ _).trans (heX i).symm)
  let y' := y + δ • ((adjointMatrix C.basis x).map (algebraMap k B) *ᵥ y)
  have hg : MvPolynomial.eval₂Hom (algebraMap k B) y' = g := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hDc : D (MvPolynomial.C c) = 0 := D.map_algebraMap c
      simp [g, perturbation, heC, hDc]
    · intro i
      rw [MvPolynomial.eval₂Hom_X']
      change y' i = e (MvPolynomial.X i) + δ * e (D (MvPolynomial.X i))
      simp [y', D, adjointDerivation, Matrix.mulVec, dotProduct, heX, heC, smul_eq_mul]
  have hy₀ (i : ι) (hi : i ∈ C.roots) : PowerSeries.constantCoeff (y i) = 0 := by
    change (PowerSeries.constantCoeff ∘ y) i = 0
    rw [hy, base, ite_eq_left hi]
  have h := C.eval₂_eq_of_squareZero τ hτ hsep q Q hz hQ y hy₀ hu x δ hδ hδ₀
  change MvPolynomial.eval₂Hom (algebraMap k B) y' Q =
    MvPolynomial.eval₂Hom (algebraMap k B) y Q at h
  rw [hg, he] at h
  have hzero : δ * e (D Q) = 0 := add_eq_left.mp h
  apply arcEval_injective C.roots f (C.localization_injective (S := S))
  change j (D Q) = j 0
  rw [map_zero]
  ext n
  have hc := congrArg (PowerSeries.coeff (n + 1)) hzero
  change PowerSeries.coeff (n + 1)
    ((PowerSeries.C ε * PowerSeries.X) * PowerSeries.map a (j (D Q))) = _ at hc
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_map, map_zero] at hc
  have hs := congrArg TrivSqZeroExt.snd hc
  change ((DualNumber.eps : DualNumber S) *
    TrivSqZeroExt.inl (PowerSeries.coeff n (j (D Q)))).snd = 0 at hs
  simpa only [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
    TrivSqZeroExt.fst_inl, zero_mul, one_mul, zero_add, map_zero] using hs

omit [CharZero k] in
/-- The chart polynomial restricts to the given polynomial on Cartan
coordinates. -/
theorem eval_eq_on_cartan (q Q : U) {z : ι → PowerSeries S}
    (hz : Solves (matrices C.matrix f) C.exponent C.roots (base C.roots f) (arc C.roots f) z)
    (hQ : Q.eval₂ (PowerSeries.C.comp ((f).comp MvPolynomial.C)) (arc C.roots f) =
      sliceValue C.roots f q C.roots z)
    (v : ι → k) (hv : ∀ i ∈ C.roots, v i = 0) : Q.eval v = q.eval v := by
  have hC : PowerSeries.constantCoeff.comp (PowerSeries.C.comp ((f).comp MvPolynomial.C)) =
      (f).comp MvPolynomial.C := by
    ext c
    exact PowerSeries.constantCoeff_C _
  have hbase : PowerSeries.constantCoeff ∘ arc C.roots f = base C.roots f :=
    funext (constantCoeff_arc C.roots f)
  have hslice : PowerSeries.constantCoeff ∘
      slice C.roots (PowerSeries.C ∘ base C.roots f) z = base C.roots f := by
    funext i
    by_cases hi : i ∈ C.roots <;> simp [slice, hi, base, hz.1]
  have h := congrArg PowerSeries.constantCoeff hQ
  rw [sliceValue, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left,
    hC, hbase, hslice] at h
  let u := base C.roots (RingHom.id U)
  have hu (p : U) :
      (f) (p.eval₂ MvPolynomial.C u) =
        p.eval₂ ((f).comp MvPolynomial.C) (base C.roots f) := by
    rw [MvPolynomial.eval₂_comp_left]
    simp only [u, map_base, RingHom.comp_id]
  have h' := C.localization_injective (S := S) ((hu Q).trans (h.trans (hu q).symm))
  let g := MvPolynomial.eval₂Hom (RingHom.id k) v
  have hgC : g.comp MvPolynomial.C = RingHom.id k := by
    ext c
    exact MvPolynomial.eval₂Hom_C _ _ _
  have hgu : g ∘ u = v := by
    funext i
    by_cases hi : i ∈ C.roots <;> simp [u, base, g, hi, hv]
  have he := congrArg g h'
  rwa [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left, hgC, hgu] at he

end
end Langlands.Algebra.HarishChandra.LieRootChart.Data
