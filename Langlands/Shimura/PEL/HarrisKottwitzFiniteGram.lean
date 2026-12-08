import Langlands.Algebra.CentralSimple.LandherrQuadraticData
import Langlands.Global.FiniteAdeleQuadraticNorm
import Langlands.Shimura.PEL.HarrisKottwitzSimilitudeField

/-! # Gram values in finite adelic coordinates -/

noncomputable section

open NumberField Filter
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open CentralSimple.Landherr GroupScheme.SU3Root
open Global (FiniteAdeles FiniteCompletion exists_eventually_quadraticNorm_finiteAdele)
open Global.FiniteAlgebraAdelicCoordinates

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "s" => D.involution

private abbrev gramField (E : Type) (m : A) [Field E] [Algebra E A] : Subalgebra E A :=
  Algebra.adjoin E ({m} : Set A)

omit [NumberField E] [IsTotallyReal E] in
private theorem commute_gramField {m : A} (x y : gramField E m) : Commute (x : A) (y : A) :=
  Algebra.commute_of_mem_adjoin_singleton_of_commute y.property
    (Algebra.commute_of_mem_adjoin_self x.property).symm

@[instance_reducible]
private def gramFieldField (hD : D.IsDivision) (m : A) : Field (gramField E m) := by
  let := D.divisionRingOfIsDivision hD
  let := D.finite
  let : FiniteDimensional E A := Module.Finite.trans F A
  let : CommRing (gramField E m) :=
    { (inferInstance : Ring (gramField E m)) with
      mul_comm := fun x y => Subtype.ext (commute_gramField x y).eq }
  exact fieldOfFiniteDimensional E (gramField E m)

omit [NumberField E] [IsScalarTower E F A] in
private theorem gramField_fixed {m : A} (hm : (s) m = m) (x : gramField E m) :
    (s) (x : A) = x := by
  obtain ⟨x, hx⟩ := x
  change (s) x = x
  induction hx using Algebra.adjoin_induction with
  | mem z hz => simpa only [Set.mem_singleton_iff.mp hz] using hm
  | algebraMap c => exact (s).apply_algebraMap c
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | mul x y hx hy hx' hy' =>
      rw [AlgebraInvolution.map_mul, hx', hy']
      exact (commute_gramField (⟨x, hx⟩ : gramField E m) ⟨y, hy⟩).eq.symm

omit [NumberField E] [IsTotallyReal E] in
private theorem commute_one_tmul_tensor {R : Type} [CommRing R] [Algebra E R]
    {a : A} (h : ∀ b : A, Commute a b) (z : R ⊗[E] A) :
    Commute ((1 : R) ⊗ₜ[E] a) z := by
  induction z using TensorProduct.inductionOn with
  | tmul r b => exact (Commute.one_left r).tmul (h b)
  | add x y hx hy => exact hx.add_right hy

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nonzero fixed element commuting with `g` has a cofinite family of Gram
solutions in its centralizer, given by evaluation of one finite adelic tensor. -/
theorem exists_finiteAdelicGram_onCofinite (hD : D.IsDivision)
    {m g : A} (hm : m ≠ 0) (hfixed : (s) m = m) (hcomm : Commute m g) :
    ∃ t : FiniteAdeles E ⊗[E] A, ∀ᶠ v : Global.FinitePlace E in cofinite,
      let R := FiniteCompletion E v
      let tv := evalTensor v t
      Commute tv ((1 : R) ⊗ₜ[E] g) ∧
        tv * (s).baseChange R tv = (1 : R) ⊗ₜ[E] m ∧
        (s).baseChange R tv * tv = (1 : R) ⊗ₜ[E] m := by
  let K := gramField E m
  let : Field K := D.gramFieldField hD m
  let := D.finite
  let : FiniteDimensional E A := Module.Finite.trans F A
  let : NumberField K := NumberField.of_module_finite E K
  let b : K := ⟨m, Algebra.self_mem_adjoin_singleton E m⟩
  have hb : b ≠ 0 := fun h => hm (congrArg Subtype.val h)
  let d := skewSq E F
  let r := algebraMap F A (skewRoot E F)
  have hd : d ≠ 0 := by
    intro h
    apply skewRoot_ne_zero E F
    have hh := algebraMap_skewSq E F
    rw [show skewSq E F = 0 from h, map_zero] at hh
    exact (mul_eq_zero.mp hh.symm).elim id id
  have hr : r ^ 2 = algebraMap E A d := by
    rw [sq, ← map_mul, ← algebraMap_skewSq, IsScalarTower.algebraMap_apply E F A]
  have hσr : (s) r = -r := by
    change (s) (algebraMap F A (skewRoot E F)) = _
    rw [D.onCenter, conjugation_unique E F _ (cmConjugation_ne_one E F),
      conjugation_skewRoot, map_neg]
  obtain ⟨X, Y, hXY⟩ := exists_eventually_quadraticNorm_finiteAdele d b hd hb
  let j : K →ₐ[E] A := (gramField E m).val
  let J (R : Type) [CommRing R] [Algebra E R] : R ⊗[E] K →ₐ[R] R ⊗[E] A :=
    Algebra.TensorProduct.lTensor R j
  let t := J (FiniteAdeles E) X +
    ((1 : FiniteAdeles E) ⊗ₜ[E] r) * J (FiniteAdeles E) Y
  refine ⟨t, ?_⟩
  filter_upwards [hXY] with v hv
  let R := FiniteCompletion E v
  let x := J R (evalTensor v X)
  let y := J R (evalTensor v Y)
  let z := (1 : R) ⊗ₜ[E] r
  let gv := (1 : R) ⊗ₜ[E] g
  let mv := (1 : R) ⊗ₜ[E] m
  have hJ (u : FiniteAdeles E ⊗[E] K) :
      evalTensor v (J (FiniteAdeles E) u) = J R (evalTensor v u) := by
    induction u using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  have ht : evalTensor v t = x + z * y := by
    simp only [t, map_add, map_mul, hJ, x, y]
    rfl
  have hfix (u : R ⊗[E] K) : (s).baseChange R (J R u) = J R u := by
    induction u using TensorProduct.inductionOn with
    | tmul a b =>
        change (s).baseChange R (a ⊗ₜ[E] (b : A)) = a ⊗ₜ[E] (b : A)
        rw [AlgebraInvolution.baseChange_tmul, D.gramField_fixed hfixed b]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hzg : ∀ w : R ⊗[E] A, Commute z w :=
    commute_one_tmul_tensor fun _ => Algebra.commutes _ _
  have hgc (u : R ⊗[E] K) : Commute (J R u) gv := by
    induction u using TensorProduct.inductionOn with
    | tmul a b =>
        exact (Commute.one_right a).tmul
          (Algebra.commute_of_mem_adjoin_singleton_of_commute b.property hcomm.symm).symm
    | add a b ha hb => rw [map_add]; exact ha.add_left hb
  have hxy : Commute x y := (Commute.all (evalTensor v X) (evalTensor v Y)).map (J R)
  have hxyz : Commute x (z * y) := (hzg x).symm.mul_right hxy
  have hσz : (s).baseChange R z = -z := by
    change (s).baseChange R ((1 : R) ⊗ₜ[E] r) = -((1 : R) ⊗ₜ[E] r)
    rw [AlgebraInvolution.baseChange_tmul, hσr, TensorProduct.tmul_neg]
  have hσt : (s).baseChange R (x + z * y) = x - z * y := by
    rw [map_add, AlgebraInvolution.map_mul, hfix, hfix, hσz, mul_neg,
      (hzg y).eq.symm, sub_eq_add_neg]
  have hzsq : z ^ 2 = algebraMap E (R ⊗[E] A) d := by
    change ((1 : R) ⊗ₜ[E] r) ^ 2 = _
    rw [Algebra.TensorProduct.tmul_pow, one_pow, hr]
    exact (Algebra.TensorProduct.includeRight : A →ₐ[E] R ⊗[E] A).commutes d
  have hnorm : x ^ 2 - (z * y) ^ 2 = mv := by
    rw [(hzg y).mul_pow, hzsq]
    have hscalar : J R (algebraMap E (R ⊗[E] K) d) = algebraMap E (R ⊗[E] A) d :=
      ((J R).restrictScalars E).commutes d
    have h := congrArg (J R) hv
    rw [map_sub, map_mul, map_pow, map_pow] at h
    change x ^ 2 - J R (algebraMap E (R ⊗[E] K) d) * y ^ 2 = mv at h
    rwa [hscalar] at h
  rw [ht]
  refine ⟨(hgc _).add_left ((hzg gv).mul_left (hgc _)), ?_, ?_⟩
  · rw [hσt, ← hxyz.sq_sub_sq, hnorm]
  · rw [hσt, ← hxyz.mul_self_sub_mul_self_eq', ← sq, ← sq, hnorm]

end Langlands.Shimura.CentralSimpleUnitaryData
