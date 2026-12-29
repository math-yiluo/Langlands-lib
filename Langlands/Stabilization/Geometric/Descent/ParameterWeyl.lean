import Langlands.Stabilization.Geometric.Descent.ParameterBoundary

/-! # Galois-fixed Weyl cosets and parameter shifts -/

noncomputable section

open CategoryTheory Langlands.Galois Langlands.ProfiniteCohomology
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open Elliptic.KerOneFiniteLevel

variable {F : Type} [Field F] {A B T : Rep.{0} ℤ Gal(AlgebraicClosure F/F)}
  {W : Type} [Group W] [DistribMulAction W T]

/-- The common dual torus in additive notation. The acting group is the
Weyl group of the descendant. The two subgroups are the Weyl group of the
connected endoscopic descendant and the intersection with the ambient
endoscopic Weyl group, respectively. -/
structure WeylData (j : B ⟶ T) (W : Type) [Group W] [DistribMulAction W T] where
  injective : Function.Injective j.hom
  fixes : ∀ (w : W) (b : B), w • j.hom b = j.hom b
  gal : Gal(AlgebraicClosure F/F) →* MulAut W
  compatible : ∀ g (w : W) (t : T), T.ρ g (w • t) = gal g w • T.ρ g t
  s : T
  stable : ∀ g, ∃ b, T.ρ g s = s + j.hom b
  connected : Subgroup W
  intersection : Subgroup W
  le : connected ≤ intersection
  centralizes : ∀ w ∈ intersection, w • s = s
  invariant : ∀ g w, w ∈ connected → gal g w ∈ connected

namespace WeylData

variable {j : B ⟶ T} (P : WeylData j W)

/-- The preimage of the fixed cosets in the normalizer. -/
def rational : Subgroup W where
  carrier := {w | w ∈ Subgroup.normalizer P.connected ∧
    ∀ g, w⁻¹ * P.gal g w ∈ P.connected}
  one_mem' := ⟨Subgroup.one_mem _, fun g => by simp⟩
  mul_mem' := by
    rintro u v ⟨hu, h⟩ ⟨hv, k⟩
    refine ⟨Subgroup.mul_mem _ hu hv, fun g => ?_⟩
    have hm := (Subgroup.mem_normalizer_iff''.mp hv (u⁻¹ * P.gal g u)).mp (h g)
    rw [map_mul, mul_inv_rev]
    convert P.connected.mul_mem hm (k g) using 1
    group
  inv_mem' := by
    rintro w ⟨hw, h⟩
    refine ⟨Subgroup.inv_mem _ hw, fun g => ?_⟩
    have hm := (Subgroup.mem_normalizer_iff.mp hw _).mp (P.connected.inv_mem (h g))
    rw [map_inv, inv_inv]
    convert hm using 1
    group

/-- Weyl elements carrying the torus parameter to itself modulo the larger centre. -/
def preserves : Subgroup W where
  carrier := {w | ∃ b, w • P.s = P.s + j.hom b}
  one_mem' := ⟨0, by rw [map_zero, add_zero, one_smul]⟩
  mul_mem' := by
    rintro u v ⟨b, hb⟩ ⟨c, hc⟩
    exact ⟨b + c, by rw [mul_smul, hc, smul_add, hb, P.fixes, map_add, add_assoc]⟩
  inv_mem' := by
    rintro w ⟨b, hb⟩
    refine ⟨-b, ?_⟩
    apply (MulAction.injective w)
    dsimp only
    rw [smul_inv_smul, smul_add, hb, P.fixes, map_neg, add_neg_cancel_right]

/-- Representatives of the largest fixed quotient on pp. 40–41. -/
def representatives : Subgroup W := P.rational ⊓ P.preserves

theorem connected_le : P.connected ≤ P.representatives := by
  intro w hw
  exact ⟨⟨Subgroup.le_normalizer hw,
    fun g => P.connected.mul_mem (P.connected.inv_mem hw) (P.invariant g w hw)⟩,
    0, by rw [map_zero, add_zero, P.centralizes w (P.le hw)]⟩

/-- The displacement in the descendant centre before taking the quotient. -/
def difference (w : P.representatives) : B :=
  Classical.choose (show ∃ b, w.val • P.s = P.s + j.hom b from w.property.2)

theorem moves (w : P.representatives) : w.val • P.s = P.s + j.hom (P.difference w) :=
  Classical.choose_spec (show ∃ b, w.val • P.s = P.s + j.hom b from w.property.2)

theorem difference_mul (u v : P.representatives) :
    P.difference (u * v) = P.difference u + P.difference v := by
  apply P.injective
  apply add_left_cancel (a := P.s)
  rw [← P.moves, Subgroup.coe_mul, mul_smul, P.moves v, smul_add, P.moves u, P.fixes,
    map_add, add_assoc]

/-- Fixedness of the coset suffices for fixedness of the displacement. -/
theorem difference_fixed (w : P.representatives) (g : Gal(AlgebraicClosure F/F)) :
    B.ρ g (P.difference w) = P.difference w := by
  have hn := P.centralizes _ (P.le (w.property.1.2 g))
  have hw : P.gal g w.val • P.s = w.val • P.s := by
    simpa only [← mul_smul, mul_inv_cancel_left] using congrArg (w.val • ·) hn
  obtain ⟨b, hb⟩ := P.stable g
  have h := congrArg (T.ρ g) (P.moves w)
  rw [P.compatible, hb, smul_add, P.fixes, hw, P.moves, map_add, hb, ← Rep.hom_comm_apply] at h
  apply P.injective
  rw [add_assoc, add_assoc, add_comm (j.hom b)] at h
  exact add_right_cancel (add_left_cancel h.symm)

variable [IsSmoothRep B]

/-- The displacement homomorphism to the fixed centre. -/
def displacement : P.representatives →* Multiplicative (boundary B).ker where
  toFun w := Multiplicative.ofAdd ⟨P.difference w, by
    rw [AddMonoidHom.mem_ker]
    apply Elliptic.KerOneFiniteLevel.cocycles_ext
    intro g
    rw [val_boundary, P.difference_fixed, sub_self, val_zero]⟩
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change P.difference 1 = 0
    apply P.injective
    apply add_left_cancel (a := P.s)
    rw [← P.moves, Subgroup.coe_one, one_smul, map_zero, add_zero]
  map_mul' u v := Multiplicative.toAdd.injective (Subtype.ext (P.difference_mul u v))

variable [NumberField F] [IsSmoothRep A] (f : A ⟶ B)

/-- A Weyl displacement gives a twist by reduction modulo the ambient centre. -/
def shift : P.representatives →* Multiplicative (twists f) :=
  (fixedMap f).toMultiplicative.comp P.displacement

theorem shift_val (w : P.representatives) : (P.shift f w).toAdd.val =
    quotient f (P.difference w) := rfl

/-- The middle group consists exactly of shifts by the ambient centre. -/
theorem mem_kernel (w : P.representatives) : w ∈ (P.shift f).ker ↔
    ∃ a, w.val • P.s = P.s + j.hom (f.hom a) := by
  have he : P.shift f w = 1 ↔ quotient f (P.difference w) = 0 :=
    ⟨fun h => congrArg (fun z : Multiplicative (twists f) => z.toAdd.val) h,
      fun h => Multiplicative.toAdd.injective (Subtype.ext h)⟩
  rw [MonoidHom.mem_ker, he, P.moves]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
    exact ⟨a, congrArg (fun b => P.s + j.hom b) ha.symm⟩
  · rintro ⟨a, ha⟩
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, P.injective (add_left_cancel ha.symm)⟩

/-- The Weyl equivalence relation between two lifts is translation by a
shift. In particular there is no choice of a Galois-fixed representative in
the lift of a twist to the larger centre. -/
theorem transport_iff (x y : B) :
    (∃ w ∈ P.rational, ∃ a, w • (P.s + j.hom x) = P.s + j.hom y + j.hom (f.hom a)) ↔
      ∃ w : P.representatives, (P.shift f w).toAdd.val = quotient f y - quotient f x := by
  constructor
  · rintro ⟨w, hw, a, ha⟩
    rw [smul_add, P.fixes] at ha
    have h : w • P.s = P.s + j.hom (y + f.hom a - x) := by
      rw [map_sub, map_add, ← add_sub_assoc, ← add_assoc P.s (j.hom y), ← ha, add_sub_cancel_right]
    let u : P.representatives := ⟨w, hw, _, h⟩
    have hu : P.difference u = y + f.hom a - x :=
      P.injective (add_left_cancel ((P.moves u).symm.trans h))
    have hz : quotient f (f.hom a) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, rfl⟩
    exact ⟨u, by rw [P.shift_val, hu, map_sub, map_add, hz, add_zero]⟩
  · rintro ⟨w, hw⟩
    rw [P.shift_val] at hw
    have hz : quotient f (P.difference w + x - y) = 0 := by
      rw [map_sub, map_add, hw, sub_add_cancel, sub_self]
    obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
    change f.hom a = P.difference w + x - y at ha
    refine ⟨w.val, w.property.1, a, ?_⟩
    rw [smul_add, P.fixes, P.moves, ha, map_sub, map_add]
    abel

/-- The intersection restricted to representatives of fixed cosets. -/
abbrev inner := P.intersection.subgroupOf P.representatives

/-- The connected Weyl subgroup in the same coordinates. -/
abbrev neutral := P.connected.subgroupOf P.representatives

omit [IsSmoothRep B] [NumberField F] in
theorem neutral_le : P.neutral ≤ P.inner := fun _ h => P.le h

theorem inner_le : P.inner ≤ (P.shift f).ker := by
  intro w hw
  apply (P.mem_kernel f w).mpr
  exact ⟨0, by rw [map_zero, map_zero, add_zero, P.centralizes w.val hw]⟩

/-- Weyl coset models for the three factors in Proposition 3.1(iii). -/
abbrev descendantOuter := P.representatives ⧸ P.neutral

abbrev components := P.inner ⧸ P.neutral.subgroupOf P.inner

abbrev pairOuter := (P.shift f).ker ⧸ P.inner.subgroupOf (P.shift f).ker

omit [IsSmoothRep B] [IsSmoothRep A] [NumberField F] in
private theorem card_step {H : Type} [Group H] {U V : Subgroup H} (h : U ≤ V) :
    Nat.card V = Nat.card (V ⧸ U.subgroupOf V) * Nat.card U := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (U.subgroupOf V),
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv]

/-- Count the Weyl shifts by the chain of fixed cosets, without asking
for fixed representatives of those cosets. -/
theorem order [Finite W] :
    Nat.card P.descendantOuter =
      Nat.card (P.shift f).range * Nat.card (P.pairOuter f) * Nat.card P.components := by
  apply mul_right_cancel₀ (Nat.card_pos (α := P.neutral)).ne'
  have h : Nat.card P.representatives =
      Nat.card (P.shift f).range * Nat.card (P.shift f).ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (P.shift f).ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange (P.shift f)).toEquiv]
  rw [← Subgroup.card_eq_card_quotient_mul_card_subgroup P.neutral, h, card_step (P.inner_le f),
    card_step P.neutral_le]
  unfold pairOuter components
  ring

end WeylData

end Langlands.Stabilization.Geometric.Descent.Parameter
