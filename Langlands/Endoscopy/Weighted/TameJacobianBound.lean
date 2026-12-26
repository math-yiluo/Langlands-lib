import Langlands.Endoscopy.Weighted.TameRootFactors
import Langlands.Endoscopy.Weighted.TameLeviFibre
import Langlands.Ngo.ToralJacobianBounds
import Langlands.Ngo.ToralJacobianProof
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! # A Jacobian bound when the Weyl order is invertible -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Ngo RootPairing Ngo.ToralWeyl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

private theorem sq_dvd_of_simple {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {ι : Type*} (a : ι → A) (J D : A)
    (ha : ∀ i, Prime (a i)) (hd : ∀ i, a i ^ 2 ∣ D)
    (hr : ∀ I : Ideal A, I.IsPrime → (∀ i, a i ∉ I) → J ∉ I)
    (hs : ∀ i, ¬ a i ^ 2 ∣ J) : J ^ 2 ∣ D := by
  have hn : J ≠ 0 := by
    simpa using hr ⊥ inferInstance (by simpa using fun i => (ha i).ne_zero)
  apply (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (pow_ne_zero 2 hn)).mpr
  intro p hp
  rw [emultiplicity_pow hp]
  by_cases h : p ∣ J
  · obtain ⟨i, hi⟩ := not_forall.mp (mt (hr _ (Ideal.isPrime_span_singleton_of_prime hp))
      (not_not.mpr (Ideal.mem_span_singleton.mpr h)))
    have hpi := Ideal.mem_span_singleton.mp (not_not.mp hi)
    have hip := hp.irreducible.dvd_symm (ha i).irreducible hpi
    have h1 : emultiplicity p J = (1 : ℕ) := emultiplicity_eq_of_dvd_of_not_dvd
      (by rw [pow_one]; exact h) (fun h' => hs i ((pow_dvd_pow_of_dvd hip 2).trans h'))
    rw [h1, Nat.cast_one, mul_one, ← pow_dvd_iff_le_emultiplicity]
    exact (pow_dvd_pow_of_dvd hpi 2).trans (hd i)
  · rw [emultiplicity_eq_zero.mpr h, mul_zero]
    exact bot_le

variable {k ι X Y : Type*} [Field k] [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] {P : RootDatum ι X Y}

/-- Divisibility in the polynomial ring for each choice of lattice basis. -/
def TameJacobianBound (F : ToralGenerators k P) : Prop :=
  ∀ B : Module.Basis (Fin (Module.finrank ℤ X)) ℤ X,
    F.jacobian B ^ 2 ∣ toralCoordinates k B (rootDiscriminant k P).val

open private Langlands.Ngo.root_sq_dvd from Langlands.Ngo.ToralJacobianProof

/-- The bound uses only invertibility of the Weyl order. -/
theorem tameJacobianBound_of_unit [P.IsReduced] (F : ToralGenerators k P)
    (hw : IsUnit (Nat.card P.weylGroup : k)) : TameJacobianBound F := by
  intro B
  have : Finite P.weylGroup := Ngo.finite_weylGroup P
  have hp := RootFactors.of_unit hw
  have hf (g : P.weylGroup) (hg : g ≠ 1) := toral_root_mem_of_order_unit g hg
    (k := k) (isUnit_of_dvd_unit (map_dvd (Nat.castRingHom k) (orderOf_dvd_natCard g)) hw)
  let := faithful k P (fun i => (hp.prime i).ne_zero) hf
  let e := toralCoordinates k B
  let := e.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have hu : IsUnit (Nat.card P.weylGroup : toralAlgebra k X) := by
    simpa using hw.map (algebraMap k (toralAlgebra k X))
  have hd := sq_dvd_of_simple _ _ _ hp.prime (Langlands.Ngo.root_sq_dvd k P)
    (fun I _ => regular B F I hf)
    (fun i => simple B F i (hp.prime i) hu (fun j => (hp.divides i j).mp))
  rw [← rows_det, ← map_pow]
  exact map_dvd e hd

end Langlands.Endoscopy.Weighted
