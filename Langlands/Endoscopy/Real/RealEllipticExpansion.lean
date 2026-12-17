import Langlands.Endoscopy.Real.RealEllipticTransport
import Langlands.Endoscopy.Real.RealEllipticSlicedStatement

/-! # The elliptic pairing sum for arbitrary special transporters -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticPlanes EllipticSum EllipticDiscriminant
  EllipticConnected EllipticPairing EllipticCompound EllipticCross EllipticSliced
open EllipticDenominator (lower adjoint difference product_representative product_pull_ne_zero)
open EllipticWeil (normalClass)
open EllipticTransport (Moves all_moves)

namespace EllipticExpansion

variable {m : ℕ} {d : ℝˣ} {s t r : PairSigns m} {a : Chart d s} {f : Chart d t}
    (E : ComplexChart a) (F : ComplexChart f) {u : CompactElliptic m}
    {k : Fin m → ℝ} {δ : full m d} {P : Pairing m}

abbrev Preserves (p : cycles m) := ∀ X ∈ lower m, adjoint p.val.2 X ∈ lower m

def chamber (p : cycles m) (h : Preserves p) : ℂ :=
  LinearMap.det (M := ↥(lower m)) (difference p.val.2 h)

/-- The reciprocal pairing at the inverse parameter, divided by the determinant on
    the negative root spaces of the transported twisted element. -/
def summand (P : Pairing m) (r : PairSigns m) (b : Half m → ℕ)
    (p : cycles m) (h : Preserves p) : ℂ :=
  ((P (normalClass m (frequency r b)⁻¹) (classOf m p))⁻¹).val / chamber p h

def weylSum (P : Pairing m) (r : PairSigns m) (b : Half m → ℕ)
    (p : SignedOrder m → cycles m) (h : ∀ w, Preserves (p w)) : ℂ :=
  (-1 : ℂ) ^ halfDim m * ∑ w, summand P r b (p w) (h w)

theorem summand_eq (hd : RealEllipticDenominatorStatement) (hP : Normalized P)
    (r : PairSigns m) (b : Half m → ℕ) (hb : b none = 0)
    (hu : Function.Injective (eigenvalues (includeCircle m u)))
    (w : SignedOrder m) {n : full m (complexUnit d)} (hn : ∃ y, n = E.lift w * E.rotate y)
    {p : cycles m} (hp : E.Represents F (E.transition F * n) u p) :
    ∃ h : Preserves p, chamber p h ≠ 0 ∧
      summand P r b p h = (signLabel m (w.pullSigns t / s) r).val * characterTerm b w u := by
  obtain ⟨h,he⟩ := hd m p.val.2
  refine ⟨h,?_⟩
  rw [summand, chamber, he, E.pairing_lift F w hn hp hP r b hb, inv_inv, Units.val_mul]
  obtain ⟨y,rfl⟩ := hn
  rw [E.represents_unique F hp (E.represents_lift F w u y), product_representative,
    characterTerm, mul_div_assoc]
  exact ⟨product_pull_ne_zero u hu w,rfl⟩

theorem real_eq (hw : RealEllipticWeylSumStatement) (hd : RealEllipticDenominatorStatement)
    (hP : Normalized P) (c : Section t) (r : PairSigns m) (b : Half m → ℕ) (hb : b none = 0)
    (hδ : F.Realizes δ u) (hu : Function.Injective (eigenvalues (includeCircle m u)))
    (n : Stabilizer t → special m d) (x : Stabilizer t → CompactElliptic m)
    (hx : ∀ v, F.HasOrder (n v).val v.val ∧ F.Realizes ((n v).val⁻¹ * δ * (n v).val) (x v))
    (l : SignedOrder m → full m (complexUnit d)) (hl : ∀ w, ∃ y, l w = E.lift w * E.rotate y)
    (p : SignedOrder m → cycles m) (hp : ∀ w, E.Represents F (E.transition F * l w) u (p w)) :
    ∃ h : ∀ w, Preserves (p w), (∀ w, chamber (p w) (h w) ≠ 0) ∧
      realSum c s r b x = weylSum P r b p h := by
  choose h hh using fun w => summand_eq E F hd hP r b hb hu w (hl w) (hp w)
  refine ⟨h,fun w => (hh w).1,?_⟩
  rw [expand_real hw c s r b hb x (fun v => conjugate_coordinates F hδ (hx v).1 (hx v).2), weylSum]
  congr 1
  exact Finset.sum_congr rfl fun w _ => (hh w).2.symm

/-- The identity lift is uniquely determined by the twisted cycle. -/
theorem first_injective : Function.Injective
    (fun p : compatible (identity m) => p.val.1) := by
  intro p q h
  refine Subtype.ext (Prod.ext h (funext fun i => ?_))
  apply Circle.ext
  change (Circle.toUnits (identity m p.val.2 i)).val = (Circle.toUnits (identity m q.val.2 i)).val
  change p.val.1 = q.val.1 at h
  rw [← p.property, ← q.property, h]

def lifted (s t : PairSigns m) (u : CompactElliptic m) (w : SignedOrder m) (y : Points m) :
    compatible (identity m) :=
  ⟨(representative m (w.pullSigns t / s, w.pullCircle u) / boundary m y,
    fun i => w.pullCircle u (some i)), by
      intro i
      change Circle.toUnits (w.pullCircle u (some i)) / (y (some i) / y (some i)) =
        Circle.toUnits (w.pullCircle u (some i))
      rw [div_self',div_one]⟩

theorem lift_exists (ht : RealEllipticToralStatement) (ho : RealEllipticWeylStatement)
    (ha : StrictAnti k) (hk : ∀ i, 0 < k i) (hEF : E.transition F ∈ special m (complexUnit d))
    (u : CompactElliptic m) (w : SignedOrder m) (g : special m (complexUnit d))
    (hg : Moves E F k w g.val) :
    ∃! p : compatible (identity m), E.Represents F g.val u p.val.1 ∧
      p.val.2 = fun i => w.pullCircle u (some i) := by
  obtain ⟨y,he,_⟩ := all_moves E F ht ho ha hk hEF w g hg
  rw [he]
  have hp := E.represents_lift F w u y
  exact ⟨lifted s t u w y,⟨hp,rfl⟩,fun _ hq => first_injective (E.represents_unique F hq.1 hp)⟩

/-- Inputs for comparing Weyl sums in the two chambers. -/
structure Hypotheses : Prop where
  toral : RealEllipticToralStatement
  weyl : RealEllipticWeylStatement
  sliced : RealEllipticSlicedStatement
  sum : RealEllipticWeylSumStatement
  connected : RealEllipticConnectedStatement
  discriminant : RealEllipticDiscriminantStatement
  denominator : RealEllipticDenominatorStatement
  cross : RealEllipticCrossStatement

variable {Y : Type*} [CommGroup Y] [TopologicalSpace Y] {π : Y →ₜ* (Fin m → Circle)}

/-- Use a single family of compatible cycles on the Weyl side and in the compound
    pairing of the transfer factor. -/
def Agreement (P : Pairing m) (e : Dual π ≃* (Lifted π →ₜ* ℂˣ)) (τ : Y →ₜ* ℂˣ)
    (c : Section t) (c' : Section r) (b : Half m → ℕ) (s : PairSigns m)
    (x : Stabilizer t → CompactElliptic m) (u : CompactElliptic m)
    (p : SignedOrder m → compatible π) : Prop :=
  ∃ (h : ∀ w, Preserves (p w).val.1) (g : ∀ w, Stable (tuple u w)),
    (∀ w, chamber (p w).val.1 (h w) ≠ 0) ∧
    (∀ w, ∃! z, Conjugate r (tuple u w) (tuple u (rep c' z))) ∧
    (∀ w w', Conjugate r (tuple u w') (tuple u w) →
      factor e τ r b (p w') (g w') = factor e τ r b (p w) (g w)) ∧
    realSum c s r b x = weylSum P r b (fun w => (p w).val.1) h ∧
    weylSum P r b (fun w => (p w).val.1) h =
      relatedSum c' (fun w => factor e τ r b (p w) (g w)) b u

theorem agreement (H : Hypotheses) (hP : Normalized P) {e : Dual π ≃* (Lifted π →ₜ* ℂˣ)}
    (he : ∀ d, e (project π d) = EllipticCompound.restrict π P d)
    (τ : Y →ₜ* ℂˣ) (c : Section t) (c' : Section r) (b : Half m → ℕ) (hb : b none = 0)
    (ha : StrictAnti k) (hk : ∀ i, 0 < k i) (hEF : E.transition F ∈ special m (complexUnit d))
    (hδ : F.Realizes δ u) (hu : Function.Injective (eigenvalues (includeCircle m u)))
    (n : Stabilizer t → special m d) (x : Stabilizer t → CompactElliptic m)
    (hx : ∀ v, F.HasOrder (n v).val v.val ∧ F.Realizes ((n v).val⁻¹ * δ * (n v).val) (x v))
    (z : SignedOrder m → special m (complexUnit d)) (hz : ∀ w, Moves E F k w (z w).val)
    (p : SignedOrder m → compatible π) (hp : ∀ w, E.Represents F (z w).val u (p w).val.1)
    (hτ : ∀ w, τ (p w).val.2 = ellipticCharacter (b + shift r) (w.pullCircle u)) :
    Agreement P e τ c c' b s x u p := by
  choose y hy using fun w => (all_moves E F H.toral H.weyl ha hk hEF w (z w) (hz w)).exists
  let l := fun w => E.lift w * E.rotate (y w)
  have hl (w) : ∃ a, l w = E.lift w * E.rotate a := ⟨y w,rfl⟩
  have hrep (w) : E.Represents F (E.transition F * l w) u (p w).val.1 := by
    rw [show E.transition F * l w = (z w).val from (hy w).symm]
    exact hp w
  obtain ⟨h,hn,hr⟩ := real_eq E F H.sum H.denominator hP c r b hb hδ hu n x hx l hl
    (fun w => (p w).val.1) hrep
  obtain ⟨g,hc,hf,hs⟩ := comparison H.sliced H.sum H.connected H.discriminant H.denominator H.cross
    hP he τ c c' b hb E F hδ hu n x hx l hl p hrep hτ
  exact ⟨h,g,hn,hc,hf,hr,hr.symm.trans hs⟩

/-- All special transporters, with the connected torus the product of ordinary circles. -/
def Expansion (k : Fin m → ℝ) (δ : full m d) (u : CompactElliptic m)
    (c : Section t) (c' : Section r) (b : Half m → ℕ) : Prop :=
  ∃ (P : Pairing m) (e : Dual (identity m) ≃* (Lifted (identity m) →ₜ* ℂˣ))
    (n : Stabilizer t → special m d) (x : Stabilizer t → CompactElliptic m),
    Normalized P ∧ (∀ d, e (project (identity m) d) = EllipticCompound.restrict (identity m) P d) ∧
    (∀ v, F.HasOrder (n v).val v.val ∧ F.Realizes ((n v).val⁻¹ * δ * (n v).val) (x v)) ∧
    (∃ z : SignedOrder m → special m (complexUnit d), ∀ w, Moves E F k w (z w).val) ∧
    ∀ z : SignedOrder m → special m (complexUnit d), (∀ w, Moves E F k w (z w).val) →
      ∃! p : SignedOrder m → compatible (identity m),
        (∀ w, E.Represents F (z w).val u (p w).val.1) ∧
        Agreement P e (connectedCharacter r b) c c' b s x u p

theorem expansion (H : Hypotheses) (hpair : RealEllipticPairingStatement)
    (hcomp : RealEllipticCompoundStatement.{0}) (c : Section t) (c' : Section r)
    (b : Half m → ℕ) (hb : b none = 0) (ha : StrictAnti k) (hk : ∀ i, 0 < k i)
    (hEF : E.transition F ∈ special m (complexUnit d))
    (hδ : F.Realizes δ u) (hu : Function.Injective (eigenvalues (includeCircle m u))) :
    Expansion E F k δ u c c' b := by
  obtain ⟨P,hP,_⟩ := (hpair m).1
  obtain ⟨e,he⟩ := hcomp m (Ordinary m) (identity m) P hP
  obtain ⟨n,x,hx⟩ := representatives F H.weyl hδ
  choose z hz using fun w => (EllipticTransport.evaluate E F H.toral H.weyl ha hk hEF w u hP).1
  refine ⟨P,e,n,x,hP,he,hx,⟨z,hz⟩,?_⟩
  intro v hv
  choose p hp using fun w => (lift_exists E F H.toral H.weyl ha hk hEF u w (v w) (hv w)).exists
  refine ⟨p,⟨fun w => (hp w).1,?_⟩,?_⟩
  · apply agreement E F H hP he _ c c' b hb ha hk hEF hδ hu n x hx v hv p (fun w => (hp w).1)
    intro w
    rw [(hp w).2]
    exact connectedCharacter_apply s t r b hb u w
  · intro q hq
    exact funext fun w => first_injective (E.represents_unique F (hq.1 w) (hp w).1)

end EllipticExpansion

end Langlands.Endoscopy.Real
