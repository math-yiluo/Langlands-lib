import Langlands.Endoscopy.Real.RealEllipticCompoundStatement
import Langlands.Endoscopy.Real.RealEllipticConnectedStatement

/-! # The trace resultant in the elliptic transfer factor -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticPlanes EllipticSum EllipticDiscriminant
  EllipticConnected EllipticPairing EllipticCompound
open EllipticDenominator (product product_ne_zero product_ne_zero_iff product_pull_ne_zero)

namespace EllipticCross

variable {m : ℕ}

/-- The weight contributed by the later planes of the other sign. -/
def shift (r : PairSigns m) : Half m → ℕ := stableWeight fun i =>
  (Finset.univ.filter fun j : Fin m => i < j ∧ r (some i) ≠ r (some j)).card

/-- Half the positive root sum for the two ordered symplectic factors. -/
def rho (r : PairSigns m) : Half m → ℕ := stableWeight fun i =>
  (Finset.univ.filter fun j : Fin m => i ≤ j ∧ r (some i) = r (some j)).card

theorem rho_add_shift (r : PairSigns m) : rho r + shift r = torusRho m := by
  funext i
  cases i with
  | none => rfl
  | some i =>
    let p := fun j : Fin m => r (some i) = r (some j)
    have he : (Finset.univ.filter fun j : Fin m => i ≤ j ∧ p j) =
        (Finset.Ici i).filter p := by ext; simp
    have hf : (Finset.univ.filter fun j : Fin m => i < j ∧ ¬p j) =
        (Finset.Ici i).filter (fun j => ¬p j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
      constructor
      · exact fun h => ⟨h.1.le, h.2⟩
      · exact fun h => ⟨lt_of_le_of_ne h.1 (fun e => h.2 (by subst j; rfl)), h.2⟩
    change (Finset.univ.filter fun j : Fin m => i ≤ j ∧ p j).card +
      (Finset.univ.filter fun j : Fin m => i < j ∧ ¬p j).card = m - i.val
    rw [he, hf, Finset.card_filter_add_card_filter_not, Fin.card_Ici]

theorem restored {k : Fin m → ℕ} (ha : StrictAnti k) (hp : ∀ i, 0 < k i) (r : PairSigns m) :
    stableWeight k - torusRho m + shift r = stableWeight k - rho r := by
  have h := torusRho_le ha hp
  rw [← rho_add_shift r] at h ⊢
  funext i
  specialize h i
  simp only [Pi.add_apply, Pi.sub_apply] at h ⊢
  omega

def monomial (r : PairSigns m) (a : Points m) : ℂˣ := ∏ i, a i ^ shift r i

theorem character_shift (r : PairSigns m) (b : Half m → ℕ) (u : CompactElliptic m) :
    ellipticCharacter (b + shift r) u = ellipticCharacter b u * monomial r (includeCircle m u) := by
  change (∏ i, includeCircle m u i ^ (b i + shift r i)) =
    (∏ i, includeCircle m u i ^ b i) * ∏ i, includeCircle m u i ^ shift r i
  simp only [pow_add, Finset.prod_mul_distrib]

def tracePair (a : Points m) (i : Fin m) : ℂ := (a (some i)).val + ((a (some i))⁻¹).val

theorem pair_identity (z w : ℂˣ) :
    (1 - (w / z).val) * (1 - ((z * w)⁻¹).val) * z.val =
      (z.val + (z⁻¹).val) - (w.val + (w⁻¹).val) := by
  simp only [div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  have hz := z.ne_zero
  have hw := w.ne_zero
  field_simp
  ring

/-- Sign needed when listing the positive block before the negative block. -/
def orderSign (r : PairSigns m) : ℂ :=
  ∏ i : Fin m, ∏ j : Fin m, if r (some i) = 1 ∧ r (some j) ≠ 1 ∧ j < i then -1 else 1

/-- The resultant of the positive and negative trace polynomials with the chamber sign. -/
def crossProduct (r : PairSigns m) (a : Points m) : ℂ :=
  orderSign r * ∏ i : Fin m, ∏ j : Fin m,
    if r (some i) = 1 ∧ r (some j) ≠ 1 then tracePair a i - tracePair a j else 1

theorem cross_congr (r : PairSigns m) {a b : Points m} (h : ∀ i, a (some i) = b (some i)) :
    crossProduct r a = crossProduct r b := by simp only [crossProduct, tracePair, h]

theorem cross_pull (r : PairSigns m) (a : Points m) (v : Stabilizer r) :
    crossProduct r (v.val.pull a) = crossProduct r a := by
  have hr (i : Fin m) : r (some (v.val.1 i)) = r (some i) := congrFun v.property (some i)
  have ht (i : Fin m) : tracePair (v.val.pull a) i = tracePair a (v.val.1 i) := by
    unfold tracePair
    rw [v.val.matches_pull a i]
    cases v.val.2 i <;> simp [SignedOrder.oriented, add_comm]
  unfold crossProduct
  congr 1
  refine Fintype.prod_equiv v.val.1 _ _ fun i => ?_
  refine Fintype.prod_equiv v.val.1 _ _ fun j => ?_
  rw [hr, hr, ht, ht]

theorem label_pull (z s r : PairSigns m) (v : Stabilizer r) :
    signLabel m (v.val.pullSigns z / s) r = signLabel m (z / s) r := by
  rw [signLabel_comm, signLabel_comm (z / s), map_div, map_div]
  congr 1
  change (∏ i, if r i = 1 then 1 else ellipticSigns m (v.val.pullSigns z) i) =
    ∏ i, if r i = 1 then 1 else ellipticSigns m z i
  refine Fintype.prod_equiv v.val.index _ _ fun i => ?_
  rw [show r (v.val.index i) = r i from congrFun v.property i]
  rfl

end EllipticCross

open EllipticCross

/-- The quotient of the chamber products cleared of all negative powers of the shift. -/
def RealEllipticCrossStatement : Prop :=
  ∀ (m : ℕ) (r : PairSigns m) (a : Points m),
    product a * (monomial r a).val = denominator (values r a) * crossProduct r a

namespace EllipticCross

variable {m : ℕ}

def blockFactor (s t r : PairSigns m) (u : CompactElliptic m) (w : SignedOrder m) : ℂ :=
  (-1 : ℂ) ^ (positive r * negative r) * (signLabel m (w.pullSigns t / s) r).val /
    crossProduct r (includeCircle m (w.pullCircle u))

theorem blockFactor_stable (s t r : PairSigns m) (u : CompactElliptic m)
    (w : SignedOrder m) (v : Stabilizer r) :
    blockFactor s t r u (w.compose v.val) = blockFactor s t r u w := by
  have h := cross_congr r (a := includeCircle m ((w.compose v.val).pullCircle u))
    (b := includeCircle m (v.val.pullCircle (w.pullCircle u)))
    (fun i => congrArg Circle.toUnits (w.pullCircle_compose v.val u i))
  rw [← v.val.pull_includeCircle, cross_pull] at h
  rw [blockFactor, blockFactor, SignedOrder.pullSigns_compose, label_pull, h]

theorem cross_ne_zero (h : RealEllipticCrossStatement) (r : PairSigns m) {a : Points m}
    (hr : Function.Injective (eigenvalues a)) : crossProduct r a ≠ 0 := by
  have hn := mul_ne_zero (product_ne_zero hr) (monomial r a).ne_zero
  rw [h m r a] at hn
  exact (mul_ne_zero_iff.mp hn).2

/-- The ratio from the quotient determinants with the reciprocal of the compound pairing.
The equal-rank epsilon and the splitting factor are taken to be one. -/
def factor {Y : Type*} [CommGroup Y] [TopologicalSpace Y] {π : Y →ₜ* (Fin m → Circle)}
    (e : Dual π ≃* (Lifted π →ₜ* ℂˣ)) (τ : Y →ₜ* ℂˣ)
    (r : PairSigns m) (b : Half m → ℕ) (x : compatible π) {a : Points m} (g : Stable a) : ℂ :=
  ((deltaII (orbitValue a) / deltaII (values r a)) /
    (deltaIV (discriminant a g) / deltaIV (lieDet r a))) * ((deltaIII e r b τ x)⁻¹).val

private theorem cancel_shift {D H R : ℂ} (hD : D ≠ 0) (hR : R ≠ 0)
    (M L B T : ℂˣ) (h : D * M.val = H * R) (ht : T * (B * M) = L * B) (c : ℂ) :
    c * (H / D) * T.val = c * L.val / R := by
  have hm : T * M = L := by
    apply mul_right_cancel (b := B)
    rw [mul_assoc, mul_comm M B, ht]
  rw [← hm, Units.val_mul, ← (div_eq_iff hR).mpr h]
  field_simp

theorem factor_eq (hc : RealEllipticConnectedStatement) (hg : RealEllipticDiscriminantStatement)
    (hd : RealEllipticDenominatorStatement) (h : RealEllipticCrossStatement)
    {Y : Type*} [CommGroup Y] [TopologicalSpace Y] {π : Y →ₜ* (Fin m → Circle)}
    {P : Pairing m} (hP : Normalized P) {e : Dual π ≃* (Lifted π →ₜ* ℂˣ)}
    (he : ∀ d, e (project π d) = EllipticCompound.restrict π P d)
    (τ : Y →ₜ* ℂˣ) (r : PairSigns m) (b : Half m → ℕ) (hb : b none = 0)
    {d : ℝˣ} {s t : PairSigns m} {a : Chart d s} {f : Chart d t}
    (E : ComplexChart a) (F : ComplexChart f) (w : SignedOrder m)
    {n : full m (complexUnit d)} (hn : ∃ c, n = E.lift w * E.rotate c)
    {u : CompactElliptic m} (hu : Function.Injective (eigenvalues (includeCircle m u)))
    (x : compatible π) (hp : E.Represents F (E.transition F * n) u x.val.1)
    (hτ : τ x.val.2 = ellipticCharacter (b + shift r) (w.pullCircle u)) :
    ∃ g : Stable (includeCircle m (w.pullCircle u)),
      factor e τ r b x g = blockFactor s t r u w := by
  let A := includeCircle m (w.pullCircle u)
  have hr : Function.Injective (eigenvalues A) :=
    (product_ne_zero_iff A).mp (product_pull_ne_zero u hu w)
  obtain ⟨g, l, _, _, hratio⟩ := hc.comparison hg hd r (unitary_includeCircle (w.pullCircle u)) hr
  obtain ⟨l', hl'⟩ := hd m A
  have hl : LinearMap.det (M := ↥(EllipticDenominator.lower m))
      (EllipticDenominator.difference A l) = product A := hl'
  have ht := cancel_lift he hP r b hb τ x E F w hn hp
  rw [hτ, character_shift] at ht
  refine ⟨g, ?_⟩
  rw [factor, hratio, (hc m r A).1, hl, blockFactor]
  exact cancel_shift (product_ne_zero hr) (cross_ne_zero h r hr) _ _ _ _ (h m r A) ht _

end EllipticCross

end Langlands.Endoscopy.Real
