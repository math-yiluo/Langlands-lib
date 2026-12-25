import Langlands.Ngo.OrdinaryResultant
import Langlands.Ngo.ComplementaryRootsProof

/-! # The degree of the complementary product in a geometric frame -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry Opposite
open scoped ValuativeRel

namespace Langlands.Ngo
open Cameral Cameral.FixedChart Local
universe u i y v j

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  {I : Type i} [Finite I] {X : Type u} {Y : Type y} [AddCommGroup X] [AddCommGroup Y]
  {G : RootDatum I X Y} {S : Scheme.{u}} {f : S ⟶ Spec (.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* G.Aut} {A : ToralTwist f ρ a}
  {r : Spec (.of (PowerSeries L)) ⟶ S}

/-- The discriminant morphism in a frame is evaluation at the full root product. -/
theorem ToralTwist.discDiscriminant_eq (s : ρ.F.obj (op (Over.mk r)))
    (c : Over.mk r ⟶ A.base.bundle) (hr : r ≫ f = Spec.algebraMap k (PowerSeries L)) :
    A.discDiscriminant c = discParam s c hr (rootDiscriminant k G) := by
  let x := (A.base.chart s).symm c
  have hx : (A.base.chart s x).left ≫ A.discriminant.left =
      x.left ≫ ((Over.pullback f).map (discriminantMap k G)).left :=
    congrArg CommaMorphism.left (A.discriminant_chart s x)
  rw [show A.base.chart s x = c from Equiv.apply_symm_apply _ _] at hx
  have he : c.left ≫ A.discriminant.left ≫ Limits.pullback.fst _ _ =
      param s c ≫ (discriminantMap k G).left := by
    rw [← Category.assoc, hx, Category.assoc]
    change x.left ≫ Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ =
      (x.left ≫ Limits.pullback.fst _ _) ≫ _
    rw [Limits.pullback.lift_fst, Category.assoc]
  rw [discParam_spec s c hr] at he
  let d := (Polynomial.aeval (R := k) (rootDiscriminant k G)).toRingHom
  let z := (discParam s c hr).toRingHom
  have hh : Spec.preimage (c.left ≫ A.discriminant.left ≫ Limits.pullback.fst _ _ :
      Spec (.of (PowerSeries L)) ⟶ Spec (.of (Polynomial k))) =
      CommRingCat.ofHom d ≫ CommRingCat.ofHom z := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp]
    exact he
  unfold ToralTwist.discDiscriminant
  rw [hh]
  change discParam s c hr (Polynomial.aeval (rootDiscriminant k G) (Polynomial.X : Polynomial k)) = _
  rw [Polynomial.aeval_X]

variable {J : Type j} [Finite J] {H : RootDatum J X Y} {h : IsRootSubdatum G H}
  {E C : Type v} [Group E] [Group C] {σ : EtaleRightTorsor S E} {Q : EtaleRightTorsor S C}
  {b : E →* H.Aut} {θ : C →* D} {φ : C →* E} {B : ToralTwist f σ b}
  {δ : Q.ChangeOfGroup ρ θ} {η : Q.ChangeOfGroup σ φ}
  {ν : B.base.bundle ⟶ A.base.bundle}
  [Module.Free ℤ X] [Module.Finite ℤ X] [G.IsReduced] [Finite G.weylGroup]

/-- The sign in the discriminant formula survives pullback to the disc. -/
theorem Cameral.IsFramedTransfer.disc_factorization (l : IsFramedTransfer h A B δ η ν)
    (s : Q.F.obj (op (Over.mk r))) (c : Over.mk r ⟶ B.base.bundle)
    (hr : r ≫ f = Spec.algebraMap k (PowerSeries L))
    {T : Finset X} (ht : IsComplementaryHalf G H T) :
    A.discDiscriminant (c ≫ ν) =
      B.discDiscriminant c * (-1) ^ T.card * discResultant s c hr h η ht ^ 2 := by
  obtain ⟨_, _, _, _, hprod⟩ := toralTransferFinite k X Y I J G H h
  obtain ⟨R, hR, he⟩ := hprod T ht
  have e : Subalgebra.inclusion (invariants_le k h) (rootDiscriminant k G) =
      rootDiscriminant k H * (-1) ^ T.card * endoscopicResultant h (invariants_le k h) ht ^ 2 := by
    rw [show endoscopicResultant h (invariants_le k h) ht = R from
      Subtype.ext ((endoscopicResultant_val h _ ht).trans hR.symm)]
    exact he
  rw [ToralTwist.discDiscriminant_eq (δ.map.app _ s) _ hr,
    ToralTwist.discDiscriminant_eq (η.map.app _ s) _ hr, discParam_transfer s c hr l,
    AlgHom.comp_apply, e, map_mul, map_mul, map_pow, map_neg, map_one, map_pow]
  rfl

end

private theorem signed_square_order {L : Type u} [Field L] {D E R : PowerSeries L} {n : ℕ}
    (hD : D ≠ 0) (he : D = E * (-1) ^ n * R ^ 2) :
    E ≠ 0 ∧ R ≠ 0 ∧ D.order.toNat = E.order.toNat + 2 * R.order.toNat := by
  rw [he] at hD
  have hE := left_ne_zero_of_mul (left_ne_zero_of_mul hD)
  have hR : R ≠ 0 := by
    intro e
    apply hD
    rw [e, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have hE' := PowerSeries.order_eq_top.not.mpr hE
  have hR' := PowerSeries.order_eq_top.not.mpr hR
  refine ⟨hE, hR, ?_⟩
  rw [he, PowerSeries.order_mul, PowerSeries.order_mul, PowerSeries.order_pow,
    PowerSeries.order_neg, PowerSeries.order_one, smul_zero, add_zero, pow_two,
    PowerSeries.order_mul, ENat.toNat_add hE' (by simp [hR']), ENat.toNat_add hR' hR', two_mul]

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.field OrdinaryPair.valuation
  OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra finite_weylGroup

namespace OrdinaryPair

/-- The chosen disc coordinate extends to the fraction field. -/
private theorem generic_coordinate (P : OrdinaryPair.{u,i,y}) :
    ∃ j : Spec (.of (LaurentSeries P.k)) ⟶ Spec (.of P.F),
      Spec.algebraMap (PowerSeries P.k) (LaurentSeries P.k) ≫
        Spec.map (CommRingCat.ofHom P.disc.toRingEquiv.toRingHom) =
      j ≫ Spec.algebraMap ↥𝒪[P.F] P.F := by
  let g := (algebraMap (PowerSeries P.k) (LaurentSeries P.k)).comp P.disc.toRingEquiv.toRingHom
  have hg : Function.Injective g :=
    (IsFractionRing.injective (PowerSeries P.k) (LaurentSeries P.k)).comp P.disc.injective
  let j : P.F →+* LaurentSeries P.k := IsFractionRing.lift hg
  refine ⟨Spec.map (CommRingCat.ofHom j), ?_⟩
  unfold Spec.algebraMap
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext fun x => (IsFractionRing.lift_algebraMap (K := P.F) hg x).symm

theorem geometricParameter_regular (P : OrdinaryPair.{u,i,y}) :
    (Spec.algebraMap (PowerSeries (AlgebraicClosure P.k)) (LaurentSeries (AlgebraicClosure P.k)) ≫
      (P.geometricParameter ≫ P.ν).left) ⁻¹ᵁ P.A.regular = ⊤ := by
  obtain ⟨j, hj⟩ := P.generic_coordinate
  let i := Spec.map (CommRingCat.ofHom P.disc.toRingEquiv.toRingHom)
  have h : (Spec.algebraMap (PowerSeries P.k) (LaurentSeries P.k) ≫ i ≫
      P.section₀.left ≫ P.ν.left) ⁻¹ᵁ P.A.regular = ⊤ := by
    rw [← Category.assoc, hj, Category.assoc, ← Category.assoc (Spec.algebraMap ↥𝒪[P.F] P.F),
      ← P.generic, ← Over.comp_left, Scheme.Hom.comp_preimage, P.reg]
    rfl
  have he := generic_extension (AlgebraicClosure P.k) (i ≫ P.section₀.left ≫ P.ν.left) h
  change (Spec.algebraMap (PowerSeries (AlgebraicClosure P.k)) (LaurentSeries (AlgebraicClosure P.k)) ≫
    ((discCoefficientExtensionMap P.k (AlgebraicClosure P.k) ≫ i) ≫ P.section₀.left) ≫
      P.ν.left) ⁻¹ᵁ P.A.regular = ⊤
  simp only [Category.assoc]
  exact he

end OrdinaryPair

theorem ordinaryResultant : OrdinaryResultantStatement.{u,i,y} := by
  intro P
  let := Fintype.ofFinite P.D.I
  let := Fintype.ofFinite (KappaRoot P.D P.d.κ)
  refine ⟨P.d.P.nonempty_discFrame _,
    (complementaryRoots.{i,i,u,y,u} _ _ _ _ P.D.datum (kappaRootDatum P.D P.d.κ)
      (kappaRootSubdatum P.D P.d.κ)).2.1, ?_⟩
  intro a T ht
  let c := P.geometricParameter
  let D := P.A.discDiscriminant (c ≫ P.ν)
  let E := P.B.discDiscriminant c
  let R := P.resultant a ht
  have hD : D ≠ 0 := by
    unfold D
    rw [ToralTwist.discDiscriminant_eq (P.d.overG.map.app _ a) _ P.geometricDisc_over]
    exact discParam_regular _ _ _ P.geometricParameter_regular
  have he : D = E * (-1) ^ T.card * R ^ 2 :=
    IsFramedTransfer.disc_factorization (X := P.D.X) (Y := P.D.Y) (G := P.D.datum)
      (H := kappaRootDatum P.D P.d.κ) P.framed a c P.geometricDisc_over ht
  obtain ⟨hE, hR, ho⟩ := signed_square_order hD he
  refine ⟨hD, hE, hR, he, ho, ?_⟩
  change R.order.toNat = (D.order.toNat - E.order.toNat) / 2
  rw [ho, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

end Langlands.Ngo
