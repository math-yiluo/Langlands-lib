import Langlands.Ngo.GradientInterpolation
import Langlands.Ngo.ToralInertia
import Langlands.Ngo.ToralGeneratorChangeProof

/-! # The Jacobian off the root hyperplanes and along a single root -/

set_option autoImplicit false
noncomputable section
open MvPolynomial RootPairing
namespace Langlands.Ngo.ToralWeyl
open GradientInterpolation

variable {k ι X Y : Type*} [Field k] [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y}
  (B : Module.Basis (Fin (Module.finrank ℤ X)) ℤ X)

local notation "S" => toralAlgebra k X
local notation "N" => Fin (Module.finrank ℤ X)

def grad : S →+ (N → S) where
  toFun x j := (toralCoordinates k B).symm (pderiv j (toralCoordinates k B x))
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

lemma grad_mul (x y : S) : grad B (x * y) = x • grad B y + y • grad B x := by
  ext j
  simp [grad, Derivation.leibniz]

lemma grad_one : grad B (1 : S) = 0 := by ext; simp [grad]

lemma grad_basis (i : N) : grad B (toralLinear k (B i)) = (1 : Matrix N N S) i := by
  ext j
  simp [grad, pderiv_X, Pi.single_apply, Matrix.one_apply, apply_ite (toralCoordinates k B).symm]

variable [Module.Free ℤ X] [Module.Finite ℤ X] (F : ToralGenerators k P)

def rows : Matrix N N S := Matrix.of fun i => grad B (F.equiv (MvPolynomial.X i)).val

lemma rows_det : toralCoordinates k B (rows B F).det = F.jacobian B := by
  rw [AlgEquiv.map_det]
  unfold ToralGenerators.jacobian polynomialJacobian
  congr 1
  ext i j : 1
  change toralCoordinates k B ((toralCoordinates k B).symm _) = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

lemma grad_mem (x : toralInvariants k P) : grad B x.val ∈ Submodule.span S (Set.range (rows B F)) := by
  obtain ⟨p, rfl⟩ := F.equiv.surjective x
  let e := toralCoordinates k B
  let f := e.toAlgHom.comp ((toralInvariants k P).val.comp F.equiv.toAlgHom)
  refine (Submodule.mem_span_range_iff_exists_fun S).mpr
    ⟨fun i => e.symm (f (pderiv i p)), ?_⟩
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ i, e.symm (f (pderiv i p)) * e.symm (pderiv j (f (MvPolynomial.X i)))) =
    e.symm (pderiv j (f p))
  rw [pderiv_substitution, map_sum]
  simp only [map_mul]

lemma trace_mem [Fintype P.weylGroup] (x : S) :
    (∑ g : P.weylGroup, grad B (g • x)) ∈ Submodule.span S (Set.range (rows B F)) := by
  rw [← map_sum]
  apply grad_mem B F ⟨_, ?_⟩
  intro g
  change g • (∑ w : P.weylGroup, w • x) = ∑ w : P.weylGroup, w • x
  rw [Finset.smul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun w => (mul_smul g w x).symm)

lemma regular [Finite P.weylGroup] (I : Ideal S) [I.IsPrime]
    (h : ∀ g : P.weylGroup, g ≠ 1 → ∃ i : ι,
        toralLinear k (P.root i) ∈ Ideal.span (Set.range fun a : S => toralAction k P g a - a))
    (ha : ∀ i, toralLinear k (P.root i) ∉ I) : (rows B F).det ∉ I := by
  classical
  let := Fintype.ofFinite P.weylGroup
  have hh (g : P.weylGroup) : g ∈ ({1} : Finset P.weylGroup) ↔ ∀ x : S, g • x - x ∈ I := by
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · intro hg
      by_contra hne
      obtain ⟨i, hi⟩ := h g hne
      exact ha i ((Ideal.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact hg x) :
        Ideal.span (Set.range fun a : S => toralAction k P g a - a) ≤ I) hi)
  obtain ⟨b, hb, he⟩ := interpolate (grad B) _ (grad_mul B) (grad_one B) (trace_mem B F)
    I {1} hh (by simp)
  have hd := det_dvd (rows B F) (b • (1 : Matrix N N S)) (by
    intro i
    have hi := he (toralLinear k (B i)) (by simp)
    rw [grad_basis] at hi
    exact hi)
  rw [Matrix.det_smul, Matrix.det_one, mul_one] at hd
  intro hj
  exact hb (Ideal.IsPrime.mem_of_pow_mem inferInstance _ (I.mem_of_dvd hd hj))

lemma simple [Finite P.weylGroup] [FaithfulSMul P.weylGroup S] (i : ι)
    (ha : Prime (toralLinear k (P.root i))) (hu : IsUnit (Nat.card P.weylGroup : S))
    (hs : ∀ j, toralLinear k (P.root i) ∣ toralLinear k (P.root j) →
      i = j ∨ P.root i = -P.root j) :
    ¬ toralLinear k (P.root i) ^ 2 ∣ (rows B F).det := by
  classical
  let := Fintype.ofFinite P.weylGroup
  let a := toralLinear k (P.root i)
  let s := weylGroup.ofIdx P i
  let H : Finset P.weylGroup := {1, s}
  let I : Ideal S := Ideal.span {a}
  have hi : I.IsPrime := Ideal.isPrime_span_singleton_of_prime ha
  have h2 := two_unit k P i hu
  have hh (g : P.weylGroup) : g ∈ H ↔ ∀ x : S, g • x - x ∈ I := by
    simp only [I, H, Ideal.mem_span_singleton, Finset.mem_insert, Finset.mem_singleton]
    exact (inertia k P i ha.ne_zero hu hs g).symm
  obtain ⟨b, hb, he⟩ := interpolate (grad B) _ (grad_mul B) (grad_one B) (trace_mem B F)
    I H hh (by simpa [H, s, Ne.symm (reflection_ne P i)] using h2)
  let L := Submodule.span S (Set.range (rows B F))
  have hm (x : S) (hx : s • x = x) : b • grad B x ∈ L := he x (by
    intro g hg
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact one_smul _ _
    · exact hx)
  have hr : (a * 2) • (b • grad B a) ∈ L := by
    have h := hm (a * a) (by
      rw [smul_mul', show s • a = -a from reflection_root k P i, neg_mul_neg])
    rw [grad_mul] at h
    convert h using 1
    module
  let c : N → S := fun j => ↑(P.coroot' i (B j))
  have hc (j : N) : ((2 * b) • (1 : Matrix N N S)) j - c j • (b • grad B a) ∈ L := by
    let x := toralLinear k (B j)
    have h := hm (x + s • x) (by
      rw [smul_add, ← mul_smul, ← sq, show s ^ 2 = 1 from reflection_sq P i, one_smul, add_comm])
    have heq : s • x = x - (P.coroot' i (B j)) • a := by
      change toralAction k P s (toralLinear k (B j)) = _
      rw [toralAction_linear, weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
        reflection_apply]
      change toralLinearMap k X _ = _
      rw [map_sub, map_zsmul]
      rfl
    rw [heq, map_add, map_sub, map_zsmul, show grad B x = _ from grad_basis B j,
      ← Int.cast_smul_eq_zsmul S] at h
    change (2 * b) • (1 : Matrix N N S) j - _ ∈ L
    unfold c
    convert h using 1
    module
  have hd := det_dvd_of_one_direction (rows B F) ((2 * b) • (1 : Matrix N N S))
    (b • grad B a) (a * 2) hr c hc
  rw [Matrix.det_smul, Matrix.det_one, mul_one, mul_assoc] at hd
  intro hbad
  have hdiv := hbad.trans hd
  rw [sq, mul_dvd_mul_iff_left ha.ne_zero] at hdiv
  have htwo : ¬ a ∣ 2 := fun h => ha.not_isUnit (isUnit_of_dvd_unit h h2)
  have hp := ha.dvd_of_dvd_pow ((ha.dvd_or_dvd hdiv).resolve_left htwo)
  exact hb (Ideal.mem_span_singleton.mpr ((ha.dvd_or_dvd hp).resolve_left htwo))

end Langlands.Ngo.ToralWeyl
