import Langlands.Ngo.ToralFormDiscriminant
import Langlands.Ngo.ToralRootPrimeProof
import Langlands.LinearAlgebra.SimpleReflectionWords
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # Root divisibility of determinants of invariant one-forms -/

set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Module

universe u v w z

namespace Langlands.Ngo

variable (k : Type u) [Field k] {ι : Type v} {X : Type w} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)

/-- Transform the polynomial entries and then multiply on the right by the transpose of
    the matrix on the weight factor. -/
theorem toralFormRows_action {n : ℕ} (L : Basis (Fin n) ℤ X)
    (ω : Fin n → toralForms k X (toralAlgebra k X)) (g : P.weylGroup) :
    let B := (L.baseChange k).baseChange (toralAlgebra k X)
    let U := (toralWeightAction k P g).baseChange (toralAlgebra k X)
    toralFormRows k L (fun i => toralFormAction k P g (ω i)) =
      (toralAction k P g).mapMatrix (toralFormRows k L ω) * (LinearMap.toMatrix B B U).transpose := by
  intro B U
  ext i j
  change B.repr (toralFormAction k P g (ω i)) j = _
  conv_lhs => rw [← B.sum_repr (ω i), map_sum, map_sum, Finsupp.finsetSum_apply]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hB : toralFormAction k P g (B l) = U (B l) := by
    dsimp only [B, U]
    rw [Basis.baseChange_apply, toralFormAction_tmul, map_one]
    rfl
  rw [toralFormAction_smul, hB, map_smul, Finsupp.smul_apply, smul_eq_mul,
    Matrix.transpose_apply, LinearMap.toMatrix_apply]
  rfl

/-- A reflection negates the determinant of a family of fixed rows. -/
theorem toralFormRows_reflection_det [Module.Free ℤ X] [Module.Finite ℤ X]
    {n : ℕ} (L : Basis (Fin n) ℤ X) (ω : Fin n → toralForms k X (toralAlgebra k X))
    (hω : ∀ i, ω i ∈ toralInvariantForms k P) (a : ι) :
    toralAction k P (RootPairing.weylGroup.ofIdx P a) (toralFormRows k L ω).det =
      -(toralFormRows k L ω).det := by
  let g := RootPairing.weylGroup.ofIdx P a
  have hg : (fun i => toralFormAction k P g (ω i)) = ω := funext fun i => hω i g
  have hu : LinearMap.det ((toralWeightAction k P g).baseChange (toralAlgebra k X)) = -1 := by
    rw [LinearMap.det_baseChange]
    change algebraMap k (toralAlgebra k X)
      (LinearMap.det ((P.reflection a).toLinearMap.baseChange k)) = _
    rw [LinearMap.det_baseChange, Langlands.LinearAlgebra.WeylCharacter.det_reflection,
      map_neg, map_one, map_neg, map_one]
  have h := congrArg Matrix.det (toralFormRows_action k P L ω g)
  rw [hg, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix, hu,
    mul_neg_one, ← AlgHom.map_det] at h
  exact neg_eq_iff_eq_neg.mp h.symm

/-- On the root hyperplane the reflection induces the identity on coefficients. -/
theorem toralAction_reflection_mod (a : ι) (f : toralAlgebra k X) :
    let q := Ideal.Quotient.mkₐ k (Ideal.span {toralLinear k (P.root a)})
    q (toralAction k P (RootPairing.weylGroup.ofIdx P a) f) = q f := by
  intro q
  have he : q.comp (toralAction k P (RootPairing.weylGroup.ofIdx P a)) = q := by
    apply toralAlgHom_ext
    intro x
    rw [AlgHom.comp_apply, toralAction_linear]
    change q (toralLinear k (P.reflection a x)) = _
    have hq : q (toralLinear k (P.root a)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hl : toralLinear k (P.reflection a x) =
        toralLinear k x - P.coroot' a x • toralLinear k (P.root a) := by
      rw [RootPairing.reflection_apply]
      simp only [toralLinear, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
        map_sub, map_zsmul]
    rw [hl, map_sub, map_zsmul, hq, smul_zero, sub_zero]
  exact AlgHom.congr_fun he f

private theorem two_ne_of_root [Finite ι] (b : P.Base) (h : GoodCharacteristic k b) (i : ι) :
    (2 : k) ≠ 0 := by
  have hbound (j : ι) : (b.height j + 1).toNat ≤ coxeterBound b := by
    let := Fintype.ofFinite ι
    exact Finset.le_sup (f := fun a => (b.height a + 1).toNat) (Finset.mem_univ j)
  let := P.indexNeg
  have hi := hbound i
  have hj := hbound (-i)
  rw [b.height_reflectionPerm_self] at hj
  intro he
  have hd := (ringChar.spec k 2).mp (by simpa only [Nat.cast_ofNat] using he)
  rcases h with h | h
  · rw [h, zero_dvd_iff] at hd
    contradiction
  · have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega

/-- An anti-invariant polynomial vanishes modulo the corresponding root. -/
theorem toralLinear_dvd_of_anti [Finite ι] (b : P.Base) (h : GoodCharacteristic k b)
    (a : ι) (f : toralAlgebra k X)
    (hf : toralAction k P (RootPairing.weylGroup.ofIdx P a) f = -f) :
    toralLinear k (P.root a) ∣ f := by
  let I := Ideal.span {toralLinear k (P.root a)}
  let q := Ideal.Quotient.mkₐ k I
  have e : q (-f) = q f := hf ▸ toralAction_reflection_mod k P a f
  rw [map_neg] at e
  have hz : (2 : k) • q f = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp e
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  exact (smul_eq_zero.mp hz).resolve_left (two_ne_of_root k P b h a)

private theorem prime_product_dvd {R : Type*} [CommRing R] (p : ι → R) (d : R)
    (hp : ∀ i, Prime (p i)) (hd : ∀ i, p i ∣ d) (s : Finset ι)
    (hs : ∀ i ∈ s, ∀ j ∈ s, p i ∣ p j → i = j) : (∏ i ∈ s, p i) ∣ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_comm]
    obtain ⟨c, hc⟩ := ih (fun a ha b hb => hs a (Finset.mem_insert_of_mem ha)
      b (Finset.mem_insert_of_mem hb))
    have h : p i ∣ (∏ j ∈ s, p j) * c := hc ▸ hd i
    have h' : p i ∣ c := by
      refine ((hp i).dvd_or_dvd h).resolve_left fun hprod => ?_
      obtain ⟨j, hj, hij⟩ := ((hp i).dvd_finsetProd_iff p).mp hprod
      have he := hs i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) hij
      exact hi (he.symm ▸ hj)
    rw [hc]
    exact mul_dvd_mul_left _ h'

/-- Separate the two signs by height. Each half product divides `d`. -/
theorem rootDiscriminant_dvd_sq_of_forall_dvd [Finite ι] (b : P.Base)
    (hp : ∀ i, Prime (toralLinear k (P.root i)))
    (hs : ∀ i j, toralLinear k (P.root i) ∣ toralLinear k (P.root j) ↔
      i = j ∨ P.root i = -P.root j)
    (d : toralAlgebra k X) (hd : ∀ i, toralLinear k (P.root i) ∣ d) :
    (rootDiscriminant k P).val ∣ d ^ 2 := by
  classical
  let := Fintype.ofFinite ι
  let := P.indexNeg
  have hneg (i j : ι) (h : P.root i = -P.root j) : b.height i = -b.height j := by
    have he : i = -j := P.root.injective (by simpa using h)
    rw [he, b.height_reflectionPerm_self]
  rw [rootDiscriminant_val, ← Finset.prod_filter_mul_prod_filter_not
    Finset.univ (fun i => 0 < b.height i), sq]
  apply mul_dvd_mul
  · refine prime_product_dvd _ d hp hd _ ?_
    intro i hi j hj hij
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    exact ((hs i j).mp hij).resolve_right fun h => by have := hneg i j h; omega
  · refine prime_product_dvd _ d hp hd _ ?_
    intro i hi j hj hij
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have hz := b.height_ne_zero i
    exact ((hs i j).mp hij).resolve_right fun h => by have := hneg i j h; omega

/-- Invariant row divisibility using the prime factor description of roots. -/
theorem toralFormDiscriminant_of_rootPrime (hp : ToralRootPrimeStatement.{u,v,w,z}) :
    ToralFormDiscriminantStatement.{u,v,w,z} := by
  intro K _ I _ M N _ _ _ _ _ _ Q _ b h n L ω hω
  obtain ⟨hprime, hsep⟩ := hp K I M N Q b h
  exact rootDiscriminant_dvd_sq_of_forall_dvd K Q b hprime hsep _ fun i =>
    toralLinear_dvd_of_anti K Q b h i _ (toralFormRows_reflection_det K Q L ω hω i)

/-- The full root product divides the squared determinant of invariant rows. -/
theorem toralFormDiscriminant : ToralFormDiscriminantStatement.{u,v,w,z} :=
  toralFormDiscriminant_of_rootPrime toralRootPrime

end Langlands.Ngo
