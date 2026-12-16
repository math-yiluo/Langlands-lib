import Langlands.Endoscopy.Real.RealEllipticRationalWeylStatement
import Langlands.Endoscopy.Real.RealEllipticDenominatorStatement

/-! # The double sum over real elliptic Weyl classes -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticPlanes EllipticDenominator

namespace EllipticPlanes.SignedOrder

variable {m : ℕ}

/-- Apply the signed ordering `w`, followed by `v`, on ordinary pairs. -/
def compose (v w : SignedOrder m) : SignedOrder m :=
  (w.1.trans v.1, fun i => xor (v.2 (w.1 i)) (w.2 i))

/-- Recover the left factor from a product and its right factor. -/
def divide (q w : SignedOrder m) : SignedOrder m :=
  (w.1.symm.trans q.1, fun j => xor (q.2 (w.1.symm j)) (w.2 (w.1.symm j)))

theorem compose_divide (q w : SignedOrder m) : (q.divide w).compose w = q := by
  apply Prod.ext
  · apply Equiv.ext; intro i
    change q.1 (w.1.symm (w.1 i)) = _
    rw [Equiv.symm_apply_apply]
  · funext i
    simp [compose, divide]

theorem divide_compose (v w : SignedOrder m) : (v.compose w).divide w = v := by
  apply Prod.ext
  · apply Equiv.ext; intro i
    change v.1 (w.1 (w.1.symm i)) = _
    rw [Equiv.apply_symm_apply]
  · funext i
    simp [compose, divide]

theorem pullSigns_compose (v w : SignedOrder m) (t : PairSigns m) :
    (v.compose w).pullSigns t = w.pullSigns (v.pullSigns t) := by
  funext i
  cases i <;> rfl

theorem pullSigns_injective (w : SignedOrder m) : Function.Injective w.pullSigns := by
  intro s t h
  funext j
  obtain ⟨i, rfl⟩ := w.index.surjective j
  exact congrFun h i

theorem pullCircle_compose (v w : SignedOrder m) (u : CompactElliptic m) (i : Fin m) :
    (v.compose w).pullCircle u (some i) = w.pullCircle (v.pullCircle u) (some i) := by
  let x := u (some (v.1 (w.1 i)))
  change (if xor (v.2 (w.1 i)) (w.2 i) then x⁻¹ else x) =
    if w.2 i then (if v.2 (w.1 i) then x⁻¹ else x)⁻¹ else (if v.2 (w.1 i) then x⁻¹ else x)
  cases v.2 (w.1 i) <;> cases w.2 i <;> simp

end EllipticPlanes.SignedOrder

namespace EllipticSum

variable {m : ℕ}

/-- Allowed sign assignments with prescribed sign on the distinguished pair. -/
abbrev Assignments (t : PairSigns m) :=
  {z : PairSigns m // z none = t none ∧ positivePlanes z = positivePlanes t}

/-- The subgroup of signed orders that occur over the reals. -/
abbrev Stabilizer (t : PairSigns m) := {v : SignedOrder m // v.pullSigns t = t}

/-- Number of ordinary positive planes. -/
def positive (t : PairSigns m) := Fintype.card {i : Fin m // t (some i) = 1}

end EllipticSum

open EllipticSum

/-- The sign orbit and the number of outer terms in the elliptic Weyl sum. -/
def RealEllipticWeylSumStatement : Prop :=
  ∀ (m : ℕ) (t : PairSigns m),
    (∀ z : PairSigns m, (∃ w : SignedOrder m, w.pullSigns t = z) ↔
      z none = t none ∧ positivePlanes z = positivePlanes t) ∧
    Fintype.card (Assignments t) = Nat.choose m (positive t)

namespace EllipticSum

variable {m : ℕ} {t : PairSigns m}

/-- A choice of signed order for each possible assignment of plane signs. -/
structure Section (t : PairSigns m) where
  rep : Assignments t → SignedOrder m
  signs : ∀ z, (rep z).pullSigns t = z.val

theorem exists_section (h : RealEllipticWeylSumStatement) (t : PairSigns m) :
    Nonempty (Section t) := by
  have hr (z : Assignments t) := ((h m t).1 z.val).mpr z.property
  choose w hw using hr
  exact ⟨w, hw⟩

variable (h : RealEllipticWeylSumStatement) (c : Section t)

include h in
theorem Section.bijective : Function.Bijective
    (fun x : Assignments t × Stabilizer t => x.2.val.compose (c.rep x.1)) := by
  constructor
  · rintro ⟨z, v⟩ ⟨z', v'⟩ he
    change v.val.compose (c.rep z) = v'.val.compose (c.rep z') at he
    have he' := congrArg (fun q : SignedOrder m => q.pullSigns t) he
    simp only [SignedOrder.pullSigns_compose, v.property, v'.property, c.signs] at he'
    obtain rfl : z = z' := Subtype.ext he'
    have hv := congrArg (fun q : SignedOrder m => q.divide (c.rep z)) he
    simp only [SignedOrder.divide_compose] at hv
    exact congrArg (Prod.mk z) (Subtype.ext hv)
  · intro q
    let z : Assignments t := ⟨q.pullSigns t, ((h m t).1 _).mp ⟨q, rfl⟩⟩
    have hv : (q.divide (c.rep z)).pullSigns t = t := by
      apply (c.rep z).pullSigns_injective
      rw [← SignedOrder.pullSigns_compose, SignedOrder.compose_divide, c.signs]
    exact ⟨(z, ⟨q.divide (c.rep z), hv⟩), q.compose_divide (c.rep z)⟩

include h in
theorem Section.sum (f : SignedOrder m → ℂ) :
    ∑ q, f q = ∑ z, ∑ v : Stabilizer t, f (v.val.compose (c.rep z)) := by
  let e := Equiv.ofBijective _ (Section.bijective h c)
  rw [← Fintype.sum_prod_type' (fun z (v : Stabilizer t) => f (v.val.compose (c.rep z)))]
  exact (Equiv.sum_comp e f).symm

/-- The quotient without the component character, in the chamber indexed by `w`. -/
def quotient (b : Half m → ℕ) (w : SignedOrder m) (u : CompactElliptic m) : ℂ :=
  ((ellipticCharacter b (w.pullCircle u))⁻¹).val / product (includeCircle m (w.pullCircle u))

theorem character_congr {b : Half m → ℕ} (hb : b none = 0) {u v : CompactElliptic m}
    (h : ∀ i, u (some i) = v (some i)) : ellipticCharacter b u = ellipticCharacter b v := by
  change (∏ i, Circle.toUnits (u i) ^ b i) = ∏ i, Circle.toUnits (v i) ^ b i
  apply Finset.prod_congr rfl
  intro i _
  cases i with
  | some i => rw [h]
  | none => simp [hb]

theorem quotient_congr {b : Half m → ℕ} (hb : b none = 0) (w : SignedOrder m)
    {u v : CompactElliptic m} (he : ∀ i, u (some i) = v (some i)) :
    quotient b w u = quotient b w v := by
  have hw (i : Fin m) : w.pullCircle u (some i) = w.pullCircle v (some i) := by
    unfold SignedOrder.pullCircle
    rw [show w.index (some i) = some (w.1 i) from rfl, he]
  unfold quotient
  congr 1
  · rw [character_congr hb hw]
  · exact product_congr fun i => congrArg Circle.toUnits (hw i)

theorem quotient_compose {b : Half m → ℕ} (hb : b none = 0) (v w : SignedOrder m)
    (u : CompactElliptic m) :
    quotient b (v.compose w) u = quotient b w (v.pullCircle u) := by
  have hc := character_congr hb (v.pullCircle_compose w u)
  unfold quotient
  rw [hc, product_congr (a := includeCircle m ((v.compose w).pullCircle u))
    (b := includeCircle m (w.pullCircle (v.pullCircle u)))
    (fun i => congrArg Circle.toUnits (v.pullCircle_compose w u i))]

/-- The real inner sums, one for each sign assignment. -/
def Section.doubleSum (s r : PairSigns m) (b : Half m → ℕ) (x : Stabilizer t → CompactElliptic m) : ℂ :=
  ∑ z : Assignments t, ((signLabel m (z.val / s) r)⁻¹).val *
    ∑ v : Stabilizer t, quotient b (c.rep z) (x v)

include h in
theorem Section.combine (s r : PairSigns m) (b : Half m → ℕ) (hb : b none = 0)
    (u : CompactElliptic m) (x : Stabilizer t → CompactElliptic m)
    (hx : ∀ v i, x v (some i) = v.val.pullCircle u (some i)) :
    c.doubleSum s r b x = ∑ w, term s t r b u w := by
  rw [Section.sum h c, Section.doubleSum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [quotient_congr hb _ (hx v), ← quotient_compose hb, term, SignedOrder.pullSigns_compose,
    v.property, c.signs, mul_inv, Units.val_mul, quotient, mul_div_assoc]

variable {d : ℝˣ} {f : Chart d t} (F : ComplexChart f) {δ : full m d} {u : CompactElliptic m}

/-- The ordinary coordinates of a real conjugate are independent of the lift in the compact coset. -/
theorem conjugate_coordinates (hδ : F.Realizes δ u) {n : full m d} {v : SignedOrder m}
    (hn : F.HasOrder n v) {x : CompactElliptic m} (hx : F.Realizes (n⁻¹ * δ * n) x)
    (i : Fin m) : x (some i) = v.pullCircle u (some i) := by
  obtain ⟨a, ha⟩ := hn
  have hx' := ha.mul (show ExtendsReal _ _ from hx)
  rw [← mul_assoc, mul_inv_cancel_left] at hx'
  have he := hx'.eq ((show ExtendsReal _ _ from hδ).mul ha)
  rw [← mul_assoc, ← F.lift_twisted v, mul_assoc _ (F.twisted _), ← F.rotate_twisted, ← mul_assoc] at he
  have he' := F.twisted_injective (mul_left_cancel he)
  rw [v.pull_includeCircle] at he'
  have hi := congrFun he' (some i)
  change Circle.toUnits (x (some i)) = Circle.toUnits (v.pullCircle u (some i)) /
    (includeCircle m a (some i) / includeCircle m a (some i)) at hi
  rw [div_self', div_one] at hi
  exact Circle.ext (congrArg Units.val hi)

/-- Choose real conjugates for all signed orders in the stabilizer. -/
theorem representatives (hw : RealEllipticWeylStatement) (hδ : F.Realizes δ u) :
    ∃ (n : Stabilizer t → special m d) (x : Stabilizer t → CompactElliptic m),
      ∀ v, F.HasOrder (n v).val v.val ∧ F.Realizes ((n v).val⁻¹ * δ * (n v).val) (x v) := by
  have hrep (v : Stabilizer t) : ∃ (n : special m d) (x : CompactElliptic m),
      F.HasOrder n.val v.val ∧ F.Realizes (n.val⁻¹ * δ * n.val) x := by
    obtain ⟨n, hn⟩ := (F.order_iff v.val hw).mpr v.property
    obtain ⟨b, hb⟩ := (F.fixedReal_of_order hδ hn).2
    refine ⟨n, b * u, hn, ?_⟩
    rw [mul_assoc, hb, inv_mul_cancel_left]
    exact F.realizes_mul hδ b
  choose n x hx using hrep
  exact ⟨n, x, hx⟩

open EllipticPairing
open EllipticWeil (normalClass)

include h in
/-- Combine the real sums into the pairing sum with the Lie algebra determinant. -/
theorem Section.comparison (hd : RealEllipticDenominatorStatement)
    {s : PairSigns m} {e : Chart d s} (E : ComplexChart e) (hδ : F.Realizes δ u)
    (hu : Function.Injective (eigenvalues (includeCircle m u)))
    (n : Stabilizer t → special m d) (x : Stabilizer t → CompactElliptic m)
    (hx : ∀ v, F.HasOrder (n v).val v.val ∧ F.Realizes ((n v).val⁻¹ * δ * (n v).val) (x v))
    (g : SignedOrder m → full m (complexUnit d)) (hg : ∀ w, ∃ a, g w = E.lift w * E.rotate a)
    (p : SignedOrder m → cycles m) (hp : ∀ w, E.Represents F (E.transition F * g w) u (p w))
    {P : Pairing m} (hP : Normalized P) (r : PairSigns m) (b : Half m → ℕ) (hb : b none = 0) :
    ∃ stable : ∀ w, ∀ X ∈ lower m, adjoint (p w).val.2 X ∈ lower m,
      (∀ w, LinearMap.det (M := ↥(lower m)) (difference (p w).val.2 (stable w)) ≠ 0) ∧
      c.doubleSum s r b x = ∑ w, (P (normalClass m (frequency r b)⁻¹) (classOf m (p w))).val /
        LinearMap.det (M := ↥(lower m)) (difference (p w).val.2 (stable w)) := by
  have ht (w) := hd.term_eq E F w (hg w) hu (hp w) hP r b hb
  choose stable hs using ht
  refine ⟨stable, fun w => (hs w).1, ?_⟩
  rw [Section.combine h c s r b hb u x (fun v => conjugate_coordinates F hδ (hx v).1 (hx v).2)]
  exact Finset.sum_congr rfl (fun w _ => (hs w).2.symm)

end EllipticSum

end Langlands.Endoscopy.Real
