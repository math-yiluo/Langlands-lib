import Langlands.Ngo.Counting.Classifying
import Langlands.CategoryTheory.GroupoidCardinality.Basic

/-! # Masses of twisted classifying groupoids -/

open CategoryTheory Langlands.GroupoidCardinality

namespace Langlands.Ngo.Counting

universe u w

namespace Classifying

section FiniteGroup

variable {P : Type u} [Group P]

/-- On a point the twist determines the whole descent datum. -/
private def twists (σ : P ≃* P) :
    TwistedPoint σ (Equiv.refl PUnit.{1}) (fun _ _ => rfl) ≃ P where
  toFun x := x.twist
  invFun p := ⟨PUnit.unit, p, rfl⟩
  left_inv _ := TwistedPoint.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl

private theorem characterSum [Fintype P] {K : Type w} [Field K] (χ : P →* Kˣ)
    (hχ : χ ≠ 1) : ∑ p : P, (χ p : K) = 0 := by
  obtain ⟨t, ht⟩ := not_forall.mp (show ¬ ∀ p, χ p = 1 from fun h => hχ (MonoidHom.ext h))
  apply eq_zero_of_mul_eq_self_left (show (χ t : K) ≠ 1 from fun h => ht (Units.ext h))
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun p => by
    change (χ t : K) * χ p = ↑(χ (t * p))
    rw [map_mul, Units.val_mul]

private theorem finiteMass [Finite P] (σ : P ≃* P) :
    ∃ h : IsFinite (Classifying σ),
      ∀ (K : Type w) [Field K] [CharZero K] (χ : P →* Kˣ) (hχ : ∀ p, χ (σ p) = χ p),
        let a := twistWeight σ (Equiv.refl PUnit.{1}) (fun _ _ => rfl) χ hχ
        (χ = 1 → weightedCard h a = 1) ∧ (χ ≠ 1 → weightedCard h a = 0) := by
  let := Fintype.ofFinite P
  let := Fintype.ofEquiv P (twists σ).symm
  refine ⟨IsFinite.actionCategory P _, ?_⟩
  intro K _ _ χ hχ a
  have hw : weightedCard (IsFinite.actionCategory P _) a =
      (∑ p : P, (χ p : K)) / (Nat.card P : K) := by
    rw [weightedCard_actionCategory]
    exact congrArg (· / (Nat.card P : K)) ((twists σ).sum_comp (fun p => (χ p : K)))
  rw [hw]
  constructor
  · intro ht
    rw [ht]
    simp only [MonoidHom.one_apply, Units.val_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]
    exact div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  · intro hn
    rw [characterSum χ hn, zero_div]

end FiniteGroup

section MultiplicativeGroup

variable (k : Type u) [Field k] [Finite k]

local notation "L" => AlgebraicClosure k

private noncomputable abbrev frob : Lˣ ≃* Lˣ :=
  Units.mapEquiv (FiniteField.geometricFrobenius k L).toMulEquiv

private noncomputable abbrev incl : kˣ →* Lˣ :=
  Units.map (algebraMap k L).toMonoidHom

local notation "σ" => frob k
local notation "ι" => incl k

/-- The Lang map for geometric Frobenius on the multiplicative group is surjective. -/
private theorem lang (r : Lˣ) : ∃ h : Lˣ, h * (σ h)⁻¹ = r := by
  have hn : 0 < Nat.card k - 1 := by rw [← Nat.card_units]; exact Nat.card_pos
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (r : L) hn
  have hz₀ : z ≠ 0 := fun h => r.ne_zero (by rw [← hz, h, zero_pow hn.ne'])
  let u := Units.mk0 z hz₀
  have hu : u ^ (Nat.card k - 1) = r := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz)
  have hσ : σ (u ^ Nat.card k) = u := by
    apply Units.ext
    exact (FiniteField.geometricFrobenius_eq_iff k L).mpr (Units.val_pow_eq_pow_val u _).symm
  refine ⟨u ^ Nat.card k, ?_⟩
  rw [hσ, mul_inv_eq_iff_eq_mul, ← hu, ← pow_succ, Nat.sub_add_cancel Nat.card_pos]

private theorem connected (x y : Classifying σ) : Nonempty (x ≅ y) := by
  obtain ⟨h, hh⟩ := lang k (y.back.twist * x.back.twist⁻¹)
  have he : h • x.back = y.back := by
    apply TwistedPoint.ext (Subsingleton.elim _ _)
    change h * x.back.twist * (σ h)⁻¹ = y.back.twist
    rw [mul_right_comm, hh, inv_mul_cancel_right]
  exact ⟨asIso (show x ⟶ y from Functor.Elements.homMk h he)⟩

private theorem fixedLabel (h : Lˣ) (hh : σ h = h) : ∃ t : kˣ, ι t = h := by
  let := Fintype.ofFinite k
  have hq : (h : L) ^ Nat.card k = h :=
    (FiniteField.geometricFrobenius_eq_iff k L).mp (congrArg Units.val hh)
  rw [Nat.card_eq_fintype_card] at hq
  obtain ⟨a, ha⟩ := (FiniteField.frobeniusAlgEquivOfAlgebraic_apply_eq_self_iff k L
    (x := (h : L))).mp hq
  have ha₀ : a ≠ 0 := fun he => h.ne_zero (by rw [← ha, he, map_zero])
  exact ⟨Units.mk0 a ha₀, Units.ext ha⟩

private theorem fixes_iff (x : Classifying σ) (h : Lˣ) : h • x.back = x.back ↔ σ h = h := by
  constructor
  · intro he
    have ht : h * x.back.twist * (σ h)⁻¹ = x.back.twist := congrArg TwistedPoint.twist he
    rw [mul_inv_eq_iff_eq_mul, mul_comm h, mul_right_inj] at ht
    exact ht.symm
  · intro hh
    apply TwistedPoint.ext (Subsingleton.elim _ _)
    change h * x.back.twist * (σ h)⁻¹ = x.back.twist
    rw [hh, mul_comm h, mul_inv_cancel_right]

/-- The arrow associated to a rational unit has its image in the closure as label. -/
private noncomputable def endEquiv (x : Classifying σ) : kˣ ≃ (x ⟶ x) := by
  let f : kˣ → (x ⟶ x) := fun t => Functor.Elements.homMk (ι t)
    ((fixes_iff k x (ι t)).mpr (Units.ext ((FiniteField.geometricFrobenius k L).commutes t)))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro s t he
    have hi : Function.Injective ι := Units.map_injective (algebraMap k L).injective
    exact hi (congrArg (fun a : x ⟶ x => a.hom) he)
  · intro a
    obtain ⟨t, ht⟩ := fixedLabel k a.hom ((fixes_iff k x a.hom).mp a.map_val)
    exact ⟨t, Functor.Elements.hom_ext ht⟩

private theorem automorphisms (x : Classifying σ) :
    ∃ e : kˣ ≃* Aut x, ∀ t, (Aut.isoEquiv (e t)).hom.hom = ι t := by
  let e : kˣ ≃ Aut x := (endEquiv k x).trans
    ((Groupoid.isoEquivHom x x).symm.trans Aut.isoEquiv.symm)
  refine ⟨{ e with map_mul' := ?_ }, fun _ => rfl⟩
  intro s t
  apply Aut.ext
  apply Iso.ext
  apply Functor.Elements.hom_ext
  exact map_mul ι s t

private theorem endCard (x : Classifying σ) : Nat.card (x ⟶ x) = Nat.card k - 1 :=
  (Nat.card_congr (endEquiv k x).symm).trans (Nat.card_units k)

private theorem multiplicativeMass :
    ∃ h : IsFinite (Classifying σ), ∀ (K : Type w) [Field K] [CharZero K],
      weightedCard h (twistWeight σ (Equiv.refl PUnit.{1}) (fun _ _ => rfl)
        (1 : Lˣ →* Kˣ) (fun _ => rfl)) = ((Nat.card k : K) - 1)⁻¹ := by
  let r : Unit → Classifying σ := fun _ => ActionCategory.objEquiv _ _ ((twists σ).symm 1)
  have hr : Function.Bijective fun i => toSkeleton (r i) := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun s => ⟨(), ?_⟩⟩
    exact toSkeleton_eq_iff.mpr (connected k _ _)
  have h : IsFinite (Classifying σ) :=
    ⟨inferInstance, Finite.of_surjective _ hr.surjective, fun x => Finite.of_equiv _ (endEquiv k x)⟩
  refine ⟨h, ?_⟩
  intro K _ _
  rw [weightedCard_eq_sum _ _ r hr, Fintype.sum_unique, endCard, Nat.cast_sub Nat.card_pos,
    Nat.cast_one]
  exact one_div _

end MultiplicativeGroup

end Classifying

/-- Ngô's classifying groupoid counts for finite groups and the multiplicative group. -/
theorem classifying : ClassifyingStatement.{u, w} := by
  refine ⟨fun _ _ _ σ => Classifying.finiteMass σ, ?_⟩
  intro k _ _
  exact ⟨Classifying.connected k, fun x => ⟨Classifying.automorphisms k x,
    Classifying.endCard k x⟩, Classifying.multiplicativeMass k⟩

end Langlands.Ngo.Counting
