import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Group.Subgroup.Ker

/-! # Twisted fixed cosets and rational representatives

For an automorphism `σ`, the twist by `j` acts on cosets by `[g] ↦ [j * σ g]`.
A solution `b` of `j * σ b = b` gives a map from the coset space of the fixed
subgroup by left multiplication by `b`.
-/

namespace Langlands.TwistedCoset

universe u v

variable {G : Type u} [Group G] (σ : G ≃* G) (K : Subgroup G)

/-- Elements fixed by the single automorphism. -/
abbrev rational := σ.toMonoidHom.eqLocus (MonoidHom.id G)

/-- Fixed elements in the subgroup, viewed inside the fixed ambient group. -/
abbrev integral := K.comap (rational σ).subtype

/-- Twisted action of the automorphism on cosets by a stable subgroup. -/
def twist (hK : ∀ k ∈ K, σ k ∈ K) (j : G) : G ⧸ K → G ⧸ K :=
  Quotient.lift (fun g : G => QuotientGroup.mk (j * σ g)) (by
    intro g g' h
    apply QuotientGroup.mk_mul_left_cancel_iff.mpr
    apply QuotientGroup.eq.mpr
    simpa only [map_mul, map_inv] using hK _ (QuotientGroup.leftRel_apply.mp h))

/-- Left multiplication by a geometric element on rational cosets. -/
def translateRational (b : G) : rational σ ⧸ integral σ K → G ⧸ K :=
  Quotient.lift (fun a : rational σ => QuotientGroup.mk (b * a.val)) (by
    intro a a' h
    apply QuotientGroup.mk_mul_left_cancel_iff.mpr
    exact QuotientGroup.eq.mpr ((QuotientGroup.leftRel_apply (s := integral σ K)).mp h))

/-- Cosets containing a representative carrying `x` into `U` by the inverse action. -/
def locus {A : Type*} [Group A] (L : Subgroup A) {X : Type*} [MulAction A X]
    (x : X) (U : Set X) : Set (A ⧸ L) :=
  {q | ∃ a : A, QuotientGroup.mk a = q ∧ a⁻¹ • x ∈ U}

/-- Lang adjustment, descent of the integral locus and change of stabilizer. -/
def DescentStatement : Prop :=
  ∀ (G : Type u) [Group G] (σ : G ≃* G) (K : Subgroup G)
    (hK : ∀ k ∈ K, σ k ∈ K), (∀ k ∈ K, ∃ a ∈ K, k * σ a = a) →
    ∀ j : G,
      (∀ q : G ⧸ K, twist σ K hK j q = q ↔
        ∃ g : G, QuotientGroup.mk g = q ∧ j * σ g = g) ∧
      ∀ b : G, j * σ b = b →
        Set.BijOn (translateRational σ K b) Set.univ {q | twist σ K hK j q = q} ∧
        ∀ (X : Type v) [MulAction G X] (x : X) (U : Set X),
          (∀ k ∈ K, ∀ y ∈ U, k • y ∈ U) →
          Set.BijOn (translateRational σ K b) (locus (integral σ K) (b⁻¹ • x) U)
            (locus K x U ∩ {q | twist σ K hK j q = q}) ∧
          (j • x = x → (∀ z : MulAction.stabilizer G x, Commute j z.val) →
            ∃ e : MulAction.stabilizer (rational σ) x ≃*
                MulAction.stabilizer (rational σ) (b⁻¹ • x),
              (∀ t, (e t).val.val = b⁻¹ * t.val.val * b) ∧
              ∀ t q, translateRational σ K b ((e t).val • q) = t.val.val • translateRational σ K b q)

end Langlands.TwistedCoset
