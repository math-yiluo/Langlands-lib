import Langlands.Algebra.RootValuation.OrbitIntegralityProof
import Langlands.Ngo.DeltaCodimension.ToralOrbitDeterminantProof
import Mathlib.RingTheory.PowerSeries.Order

/-! # Integrality of Cartan lifts from orbit determinants -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo.DeltaCodimension

open RootValuation

section Leading

open PowerSeries

variable {K : Type*} [Field K] {R : ValuationSubring K}

private theorem mem_of_square_mem {a : K} (ha : a ≠ 0) (hs : a ^ 2 ∈ R) : a ∈ R := by
  rcases R.mem_or_inv_mem a with h | h
  · exact h
  · simpa only [sq, mul_assoc, mul_inv_cancel₀ ha, mul_one] using R.mul_mem _ _ hs h

/-- Extract the leading unit of the determinant from the discriminant identity. -/
private theorem leading_of_square_mul {a b c : PowerSeries K} {d n : ℕ}
    (ha : ∀ m, coeff m (a ^ 2) ∈ R) (hb : ∀ m, coeff m b ∈ R)
    (hc : UnitLeadingTerm R d c) (h : a ^ 2 * b = c ^ n) :
    UnitLeadingTerm R a.order.toNat a := by
  let L : PowerSeries K →* K :=
    { toFun := fun s => constantCoeff s.divXPowOrder
      map_one' := by rw [divXPowOrder_one, map_one]
      map_mul' := by intro s t; rw [divXPowOrder_mul, map_mul] }
  have lead (s : PowerSeries K) : L s = coeff s.order.toNat s :=
    constantCoeff_divXPowOrder
  have lc : L c = coeff d c := by
    rw [lead, order_eq_nat.mpr ⟨hc.2.1, hc.1⟩, ENat.toNat_natCast]
  have eq : L a ^ 2 * L b = coeff d c ^ n := by
    rw [← map_pow, ← map_mul, h, map_pow, lc]
  have hn : L a ^ 2 * L b ≠ 0 := eq.symm ▸ pow_ne_zero n hc.2.1
  have hna : L a ≠ 0 := fun e => hn (by rw [e, sq, zero_mul, zero_mul])
  have hnb : L b ≠ 0 := right_ne_zero_of_mul hn
  have hsa : L a ^ 2 ∈ R := by rw [← map_pow, lead]; exact ha _
  have hsi : (L a)⁻¹ ^ 2 ∈ R := by
    have hprod : (L a ^ 2 * L b)⁻¹ ∈ R := by
      rw [eq, ← inv_pow]
      exact R.pow_mem hc.2.2.2 n
    have hrb : L b ∈ R := by rw [lead]; exact hb _
    rw [inv_pow, ← mul_one ((L a ^ 2)⁻¹), ← inv_mul_cancel₀ hnb, ← mul_assoc,
      ← mul_inv]
    exact R.mul_mem _ _ hprod hrb
  refine ⟨fun m hm => coeff_of_lt_order_toNat m hm, ?_⟩
  rw [← lead]
  exact ⟨hna, mem_of_square_mem hna hsa, mem_of_square_mem (inv_ne_zero hna) hsi⟩

end Leading

section Orbit

universe uG uK

variable {G : Type uG} {A : Type*} {K : Type uK} [Group G] [Fintype G] [CommRing A] [Field K]

private theorem symm_translate {B : Type*} [CommRing B] (f : G → B) (w : G) (r : ℕ) :
    (∑ S ∈ Finset.univ.powersetCard r, ∏ i ∈ S, f (w * i)) =
      ∑ S ∈ Finset.univ.powersetCard r, ∏ i ∈ S, f i := by
  let e := Equiv.mulLeft w
  conv_rhs => rw [← Finset.map_univ_equiv e, Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun S _ => ?_
  exact (Finset.prod_map S e.toEmbedding f).symm

/-- Form elementary symmetric functions before specializing the diagonal variables.
Each coefficient is fixed by left translation on the orbit. -/
private theorem symm_coeff_fixed {σ : Type*} (F : G → A →+* A)
    (hF : ∀ w g, (F w).comp (F g) = F (w * g)) (p : MvPolynomial σ A)
    (r : ℕ) (d : σ →₀ ℕ) (w : G) :
    let q := ∑ S ∈ Finset.univ.powersetCard r, ∏ i ∈ S, MvPolynomial.map (F i) p
    F w (q.coeff d) = q.coeff d := by
  intro q
  have hq : MvPolynomial.map (F w) q = q := by
    simp only [q, map_sum, map_prod, MvPolynomial.map_map, hF]
    exact symm_translate (fun i => MvPolynomial.map (F i) p) w r
  rw [← MvPolynomial.coeff_map, hq]

/-- Evaluate at all diagonal integral series. The image of the evaluation
lies in the integral series whenever the coefficient values do. -/
private theorem coeff_eval_mem (R : ValuationSubring K) (y : A →+* PowerSeries K)
    (q : MvPolynomial (PowerSeries R) A)
    (h : ∀ d m, PowerSeries.coeff m (y (q.coeff d)) ∈ R) (n : ℕ) :
    PowerSeries.coeff n (MvPolynomial.eval₂Hom y (PowerSeries.map R.subtype) q) ∈ R := by
  let u := PowerSeries.map R.subtype
  have hq : MvPolynomial.eval₂ y u q ∈ u.range := by
    rw [MvPolynomial.eval₂_eq]
    refine sum_mem fun d _ => u.range.mul_mem ?_ (prod_mem fun i _ =>
      u.range.pow_mem (RingHom.mem_range_self u i) _)
    refine ⟨PowerSeries.mk fun m => ⟨PowerSeries.coeff m (y (q.coeff d)), h d m⟩, ?_⟩
    ext m
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    rfl
  obtain ⟨s, hs⟩ := hq
  change PowerSeries.coeff n (MvPolynomial.eval₂ y u q) ∈ R
  rw [← hs, PowerSeries.coeff_map]
  exact (PowerSeries.coeff n s).property

/-- The image of simultaneous evaluation is a subring of tuples. Variables
supply the diagonal series, and constant polynomials supply the orbit rows. -/
private theorem integral_orbit [DecidableEq G]
    (hi : OrbitIntegralityStatement.{uK, uG})
    (R : ValuationSubring K) (y : A →+* PowerSeries K) (F : G → A →+* A)
    (hF : ∀ w g, (F w).comp (F g) = F (w * g))
    (hy : ∀ a, (∀ g, F g a = a) → ∀ n, PowerSeries.coeff n (y a) ∈ R)
    (M : Matrix G G (PowerSeries K)) (d : ℕ)
    (hM : ∀ i, ∃ a, ∀ g, M i g = y (F g a)) (hd : UnitLeadingTerm R d M.det)
    (a : A) (g : G) (n : ℕ) : PowerSeries.coeff n (y (F g a)) ∈ R := by
  let u := PowerSeries.map R.subtype
  let E := MvPolynomial.eval₂Hom y u
  let T : MvPolynomial (PowerSeries R) A →+* (G → PowerSeries K) :=
    RingHom.pi fun i => E.comp (MvPolynomial.map (F i))
  have hrow (x : A) : (fun i => y (F i x)) ∈ T.range := by
    refine ⟨MvPolynomial.C x, funext fun i => ?_⟩
    change E (MvPolynomial.map (F i) (MvPolynomial.C x)) = y (F i x)
    rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
  have hdiag (s : PowerSeries R) : (fun _ : G => u s) ∈ T.range := by
    refine ⟨MvPolynomial.X s, funext fun i => ?_⟩
    change E (MvPolynomial.map (F i) (MvPolynomial.X s)) = u s
    rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
  have hs : IntegralSymmetricValues R T.range := by
    rintro _ ⟨p, rfl⟩ r m
    let q := ∑ S ∈ Finset.univ.powersetCard r, ∏ i ∈ S, MvPolynomial.map (F i) p
    have eq : (∑ S ∈ Finset.univ.powersetCard r, ∏ i ∈ S, T p i) = E q := by
      simp only [q, map_sum, map_prod]
      rfl
    rw [eq]
    exact coeff_eval_mem R y q (fun e => hy _ (symm_coeff_fixed F hF p r e)) m
  refine hi K G R T.range ?_ ?_ hs M d ?_ hd _ (hrow a) g n
  · intro x hx
    simpa only [u, PowerSeries.map_C, ValuationSubring.subtype_apply] using
      hdiag (PowerSeries.C ⟨x, hx⟩)
  · simpa only [u, PowerSeries.map_X] using hdiag PowerSeries.X
  · intro i
    obtain ⟨x, hx⟩ := hM i
    rw [funext hx]
    exact hrow x

end Orbit

universe u v w z t

private theorem toralOrbitIntegral_of_orbitCriteria
    (hdet : ToralOrbitDeterminantStatement.{u,v,w,z})
    (hi : OrbitIntegralityStatement.{t,max v w z}) :
    ToralOrbitIntegralStatement.{u,v,w,z,t} := by
  classical
  intro k ι X Y _ _ _ _ _ _ _ _ _ P _ _ b hb K _ R y d hy hd a m
  let _ := Fintype.ofFinite P.weylGroup
  obtain ⟨f, q, n, hq, s, hs⟩ := hdet k ι X Y P b hb
  let M := y.mapMatrix (orbitMatrix P f)
  have hsq : y q.val = M.det ^ 2 := by rw [hq, map_pow, RingHom.map_det]
  have hin : ∀ j, PowerSeries.coeff j (M.det ^ 2) ∈ R := by rw [← hsq]; exact hy q
  have he : M.det ^ 2 * y s.val = y (rootDiscriminant k P).val ^ n := by
    rw [← hsq, ← map_mul, ← map_pow]
    exact congrArg (fun x : toralInvariants k P => y x.val) hs.symm
  have hu := leading_of_square_mul hin (hy s) hd he
  let F := fun g => (toralAction k P g).toRingHom
  have hF (w g) : (F w).comp (F g) = F (w * g) := by
    unfold F
    rw [map_mul]
    rfl
  have hone : F 1 a = a := by unfold F; rw [map_one]; rfl
  rw [← hone]
  exact integral_orbit hi R y F hF (fun x hx => hy ⟨x, hx⟩) M _
    (fun i => ⟨f i, fun _ => rfl⟩) hu a 1 m

/-- Every coefficient of the Cartan lift belongs to the valuation subring. -/
theorem toralOrbitIntegral : ToralOrbitIntegralStatement :=
  toralOrbitIntegral_of_orbitCriteria toralOrbitDeterminant orbitIntegrality

end Langlands.Ngo.DeltaCodimension
