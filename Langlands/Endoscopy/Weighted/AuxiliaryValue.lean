import Langlands.Endoscopy.Weighted.AuxiliaryFrobenius
import Langlands.Endoscopy.Weighted.AuxiliaryWeyl
import Langlands.Endoscopy.Weighted.LeviQuotientLift

/-! # Rational invariant coordinates at a split auxiliary place -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LeviQuotientChart
open Nonstandard Ngo Langlands.Galois.FiniteField

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {P : RootDatum ι U V}
  {D : BasedDatum} {S : Set D.I} (C : LeviQuotientChart D S P)
  (k K : Type*) [Field k] [Field K] [Finite K] [Algebra k K]

/-- A value over the residue field with an ambient regular lift over `L`
on which Frobenius acts through an elliptic element. -/
structure AuxiliaryValue (L : Type*) [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [Finite L] where
  value : toralInvariants k P →ₐ[k] K
  vector : ToralPoint D L
  regular : ToralRegular vector
  image (f : toralInvariants k P) : algebraMap K L (value f) = C.point k vector f
  w : D.X ≃ₗ[ℤ] D.X
  mem : w ∈ leviWeyl D S
  elliptic : IsLeviElliptic S w
  frobenius (χ : D.X) : arithmetic K L (vector χ) = weylPoint w vector χ

variable {L : Type*} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] [Finite L]

/-- Any Weyl-stable Frobenius orbit yields a rational invariant value. -/
theorem exists_value_of_frobenius {X : ToralPoint D L} {w : D.X ≃ₗ[ℤ] D.X}
    (hw : w ∈ leviWeyl D S) (hX : ∀ χ, arithmetic K L (X χ) = weylPoint w X χ) :
    ∃ a : toralInvariants k P →ₐ[k] K, ∀ f, algebraMap K L (a f) = C.point k X f := by
  let σ := arithmetic K L
  have hlift : (σ.toAlgHom.restrictScalars k).comp (C.lift k X) =
      C.lift k (weylPoint w X) := by
    apply toralAlgHom_ext
    intro u
    obtain ⟨χ, rfl⟩ := C.weight.surjective u
    rw [AlgHom.comp_apply, lift_linear, lift_linear]
    exact hX χ
  have horb : toralOrbit S X = toralOrbit S (weylPoint w X) :=
    toralOrbit_eq_iff.mpr ⟨w, hw, rfl⟩
  have hfix (f : toralInvariants k P) : σ (C.point k X f) = C.point k X f :=
    (DFunLike.congr_fun hlift f.val).trans (DFunLike.congr_fun (C.point_eq k horb).symm f)
  let j := IsScalarTower.toAlgHom k K L
  have hr (f : toralInvariants k P) : C.point k X f ∈ j.range := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (C.point k X f)).mpr
    intro τ
    obtain ⟨i, rfl⟩ := arithmetic_generates K L τ
    suffices ∀ n : ℕ, (σ ^ n) (C.point k X f) = C.point k X f from this i
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hfix]
  let e := AlgEquiv.ofInjectiveField j
  let a := (C.point k X).codRestrict j.range hr
  exact ⟨e.symm.toAlgHom.comp a, fun f => congrArg Subtype.val (e.apply_symm_apply (a f))⟩

namespace AuxiliaryValue

theorem nonempty (L : Type*) [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [Finite L]
    (hW : IsUnit (Nat.card D.datum.weylGroup : k)) (hq : Nat.card D.I < Nat.card K)
    (hd : Nat.card (leviWeyl D S) ∣ Module.finrank K L) :
    Nonempty (C.AuxiliaryValue k K L) := by
  obtain ⟨w, hw, hell⟩ := exists_leviElliptic D S
  have hpow := orderOf_dvd_iff_pow_eq_one.mp (((leviWeyl D S).orderOf_dvd_natCard hw).trans hd)
  obtain ⟨X, hreg, hX⟩ := exists_regular_frobenius K L w hpow
    (by simpa only [map_natCast] using hW.map (algebraMap k K)) hq
  obtain ⟨a, ha⟩ := C.exists_value_of_frobenius k K hw hX
  exact ⟨a, X, hreg, ha, w, hw, hell, hX⟩

/-- A residue extension of degree the order of the reflection group suffices. -/
theorem exists_extension (hW : IsUnit (Nat.card D.datum.weylGroup : k))
    (hq : Nat.card D.I < Nat.card K) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra k L) (_ : IsScalarTower k K L)
      (_ : Finite L), Module.finrank K L = Nat.card (leviWeyl D S) ∧
        Nonempty (C.AuxiliaryValue k K L) := by
  let : NeZero (Nat.card (leviWeyl D S)) := ⟨Nat.card_pos.ne'⟩
  let : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩
  let E := FiniteField.Extension K (ringChar K) (Nat.card (leviWeyl D S))
  let : Algebra k E := ((algebraMap K E).comp (algebraMap k K)).toAlgebra
  let : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hdeg : Module.finrank K E = Nat.card (leviWeyl D S) :=
    FiniteField.finrank_extension K (ringChar K) _
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hdeg,
    nonempty C k K E hW hq hdeg.symm.dvd⟩

variable {C k K}

theorem discriminant [Finite ι] (a : C.AuxiliaryValue k K L) :
    a.value (rootDiscriminant k P) ≠ 0 := by
  intro hz
  have h := a.image (rootDiscriminant k P)
  rw [hz, map_zero, point_discriminant] at h
  exact ToralPoint.leviProduct_ne_zero a.regular h.symm

end AuxiliaryValue
end Langlands.Endoscopy.Weighted.LeviQuotientChart
