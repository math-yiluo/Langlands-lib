import Langlands.Endoscopy.Weighted.UpperQuotientJet

/-! # Regular Levi fibres under the ambient Weyl order hypothesis -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo Langlands.AlgebraicGeometry.AffineFreeLocus

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000

universe u v w z t
variable {ι : Type v} {U : Type w} {V : Type z} [AddCommGroup U] [AddCommGroup V]
  {P : RootDatum ι U V} {D : BasedDatum} {S : Set D.I}
  {k : Type u} [Field k] {K : Type t} [Field K] [Algebra k K]

namespace LeviQuotientChart
variable (C : LeviQuotientChart D S P)

include C in
theorem weyl_card_dvd : Nat.card P.weylGroup ∣ Nat.card D.datum.weylGroup := by
  let f := (RootPairing.Equiv.weightHom P).domRestrict P.weylGroup
  have hinj : Function.Injective f.rangeRestrict := by
    intro a b h
    exact Subtype.ext (RootPairing.Equiv.weightHom_injective P (congrArg Subtype.val h))
  have hd := Subgroup.card_dvd_of_injective f.rangeRestrict hinj
  rw [show f.range = (leviWeyl D S).map C.conjugate from C.weyl_image.symm] at hd
  exact hd.trans (((leviWeyl D S).card_map_dvd C.conjugate).trans (leviWeyl_card_dvd S))

include C in
theorem weyl_unit (k : Type*) [Field k] [Algebra k K]
    (hw : IsUnit (Nat.card D.datum.weylGroup : K)) : IsUnit (Nat.card P.weylGroup : k) := by
  have hu : IsUnit (Nat.card P.weylGroup : K) :=
    isUnit_of_dvd_unit (map_dvd (Nat.castRingHom K) C.weyl_card_dvd) hw
  apply isUnit_iff_ne_zero.mpr
  intro h
  exact hu.ne_zero (by simpa using congrArg (algebraMap k K) h)

/-- Existence and orbit description of every geometric fibre off the Levi discriminant. -/
def RegularFibres [Finite ι] (k : Type*) [Field k] (K : Type*) [Field K] [Algebra k K] : Prop :=
  ∀ a : toralInvariants k P →ₐ[k] K, a (rootDiscriminant k P) ≠ 0 →
    (∃ X : ToralPoint D K, C.point k X = a) ∧
    ∀ X Y : ToralPoint D K, C.point k X = a → C.point k Y = a → toralOrbit S X = toralOrbit S Y

end LeviQuotientChart

variable [Finite ι] [Module.Free ℤ U] [Module.Finite ℤ U]

/-- A nontrivial Weyl element acts without fixed points off a root hyperplane,
provided just its own order is invertible. -/
theorem toral_root_mem_of_order_unit (g : P.weylGroup) (hg : g ≠ 1)
    (hu : IsUnit (orderOf g : k)) :
    ∃ i : ι, toralLinear k (P.root i) ∈ Ideal.span
      (Set.range fun a : toralAlgebra k U => toralAction k P g a - a) := by
  obtain ⟨i, hi⟩ := exists_root_sum_pow_smul_eq_zero P g hg
  let I := Ideal.span (Set.range fun a : toralAlgebra k U => toralAction k P g a - a)
  let l : U →+ toralAlgebra k U := (SymmetricAlgebra.ι k _).toAddMonoidHom.comp
    (TensorProduct.mk ℤ k U 1).toAddMonoidHom
  have hdiff (m : ℕ) : l (P.root i) - l (g ^ m • P.root i) ∈ I := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_smul, ← sub_sub_sub_cancel_right _ _ (l (g ^ m • P.root i))]
      apply I.sub_mem ih
      apply Ideal.subset_span
      exact ⟨toralLinear k (g ^ m • P.root i), by dsimp only; rw [toralAction_linear]; rfl⟩
  have hs : (∑ m ∈ Finset.range (orderOf g), (l (P.root i) - l (g ^ m • P.root i))) ∈ I :=
    I.sum_mem (fun m _ => hdiff m)
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← map_sum, hi, map_zero, sub_zero,
    Finset.card_range, nsmul_eq_mul] at hs
  have hu' : IsUnit (orderOf g : toralAlgebra k U) := by
    simpa using hu.map (algebraMap k (toralAlgebra k U))
  exact ⟨i, (I.unit_mul_mem_iff_mem hu').mp hs⟩

namespace LeviQuotientChart

/-- Tameness of the ambient Weyl group suffices for all regular Levi fibres. -/
theorem regularFibres_of_unit (C : LeviQuotientChart D S P) (k : Type u) [Field k] [Algebra k K]
    [IsSepClosed K] (hw : IsUnit (Nat.card D.datum.weylGroup : K)) : C.RegularFibres k K := by
  intro a ha
  have : Finite P.weylGroup := Ngo.finite_weylGroup P
  have : Module.Finite (toralInvariants k P) (toralAlgebra k U) := toralAlgebra_finite k U ι V P
  have hd : rootDiscriminant k P ≠ 0 := fun h => ha (h ▸ map_zero a)
  obtain ⟨_, _, _, _, hpts⟩ := freeLocus.{max u w,max v w z,t}
    (toralInvariantAction k P) (rootDiscriminant k P) hd (toralInvariantAction_fixed k P)
    (fun g hg => by
      have hu : IsUnit (orderOf g : k) := isUnit_of_dvd_unit
        (map_dvd (Nat.castRingHom k) (orderOf_dvd_natCard g)) (C.weyl_unit k hw)
      obtain ⟨i, hi⟩ := toral_root_mem_of_order_unit g hg hu
      exact rootDiscriminant_mem_of_root_mem k P hi)
  obtain ⟨⟨x, hx⟩, ht⟩ := hpts a.toRingHom ha
  constructor
  · let y : toralAlgebra k U →ₐ[k] K := { x with commutes' := fun r =>
      (RingHom.congr_fun hx (algebraMap k (toralInvariants k P) r)).trans (a.commutes r) }
    refine ⟨C.vector k y, ?_⟩
    rw [point, lift_vector]
    exact AlgHom.ext fun r => RingHom.congr_fun hx r
  · intro X Y hX hY
    obtain ⟨g, hg, _⟩ := ht (C.lift k X).toRingHom (C.lift k Y).toRingHom
      (congrArg AlgHom.toRingHom hX) (congrArg AlgHom.toRingHom hY)
    have hm : g.val.weightEquiv ∈ (leviWeyl D S).map C.conjugate := by
      rw [C.weyl_image]
      exact ⟨g, rfl⟩
    obtain ⟨r, hr, he⟩ := hm
    refine toralOrbit_eq_iff.mpr ⟨r, hr, ?_⟩
    ext χ
    have h : C.lift k X (toralAction k P g⁻¹ (toralLinear k (C.weight χ))) =
        C.lift k Y (toralLinear k (C.weight χ)) := RingHom.congr_fun hg _
    rw [toralAction_linear, lift_linear] at h
    change C.lift k X (toralLinear k (g.val.weightEquiv⁻¹ (C.weight χ))) = Y χ at h
    rw [← he, ← map_inv, conjugate_apply, lift_linear] at h
    exact h

end LeviQuotientChart
end Langlands.Endoscopy.Weighted
