import Langlands.Shimura.Unitary.KottwitzCompletedLattices
import Langlands.Shimura.Unitary.KottwitzChart

/-! # Conjugation of the local factors of a CM algebra -/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzUnramified

open Langlands.Global.AdelicFunctoriality

variable {E K : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K] [Algebra.IsQuadraticExtension E K]
  {p : HeightOneSpectrum (𝓞 ℚ)}

local notation "c" => AlgEquiv.toRingEquiv (cmConjugation E K)
local notation "bar" => placeConj (E := E) p
local notation "L" => fun q : FinitePlacesAbove K p => HeightOneSpectrum.adicCompletion K (Subtype.val q)

/-- The extension of CM conjugation between conjugate completed fields. -/
def completedConj (q : FinitePlacesAbove K p) : L (bar q) ≃+* L q := finiteCompletionEquiv c q.1

omit [NumberField E] in
@[simp] theorem completedConj_algebraMap (q : FinitePlacesAbove K p) (x : K) :
    completedConj (E := E) q (algebraMap K (L (bar q)) x) = algebraMap K (L q) (c x) :=
  finiteCompletionEquiv_coe c q.1 x

omit [NumberField E] in
theorem completedConj_integral (q : FinitePlacesAbove K p) (x : L (bar q)) :
    completedConj (E := E) q x ∈ q.1.adicCompletionIntegers K ↔
      x ∈ (bar q).1.adicCompletionIntegers K := finiteCompletionEquiv_integral c q.1 x

omit [NumberField E] in
/-- Conjugation identifies the two embeddings of the completion of a fixed base field. -/
theorem completedConj_completionMap {F : Type*} [Field F] [NumberField F] [Algebra F K]
    (v : HeightOneSpectrum (𝓞 F)) (q : FinitePlacesAbove K p)
    [q.1.asIdeal.LiesOver v.asIdeal] [(bar q).1.asIdeal.LiesOver v.asIdeal]
    (hfix : ∀ a : F, c (algebraMap F K a) = algebraMap F K a) (s : v.adicCompletion F) :
    completedConj (E := E) q (FiniteExtension.completionMap v (bar q).1 s) =
      FiniteExtension.completionMap v q.1 s := by
  have h := (denseRange_algebraMap F v).equalizer
    ((continuous_finiteCompletionEquiv c q.1).comp
      (FiniteExtension.continuous_completionMap v (bar q).1))
    (FiniteExtension.continuous_completionMap v q.1) (by
      funext a
      change completedConj q (FiniteExtension.completionMap v (bar q).1
        (algebraMap F (v.adicCompletion F) a)) =
          FiniteExtension.completionMap v q.1 (algebraMap F (v.adicCompletion F) a)
      rw [FiniteExtension.completionMap_coe, FiniteExtension.completionMap_coe,
        completedConj_algebraMap, hfix])
  exact congrFun h s

/-- Completed conjugation with its source indexed by a specified conjugate place. -/
def completedConjTo (q r : FinitePlacesAbove K p) (e : bar q = r) : L r ≃+* L q :=
  e ▸ completedConj (E := E) q

omit [NumberField E] in
@[simp] theorem completedConjTo_algebraMap (q r : FinitePlacesAbove K p) (e : bar q = r)
    (x : K) :
    completedConjTo q r e (algebraMap K (L r) x) = algebraMap K (L q) (c x) := by
  subst r
  exact completedConj_algebraMap q x

omit [NumberField E] in
theorem completedConjTo_integral (q r : FinitePlacesAbove K p) (e : bar q = r) (x : L r) :
    completedConjTo q r e x ∈ q.1.adicCompletionIntegers K ↔
      x ∈ r.1.adicCompletionIntegers K := by
  subst r
  exact completedConj_integral q x

omit [NumberField E] in
theorem continuous_completedConjTo (q r : FinitePlacesAbove K p) (e : bar q = r) :
    Continuous (completedConjTo q r e) := by
  subst r
  exact continuous_finiteCompletionEquiv c q.1

omit [NumberField E] in
theorem completedConjTo_completionMap {F : Type*} [Field F] [NumberField F] [Algebra F K]
    (v : HeightOneSpectrum (𝓞 F)) (q r : FinitePlacesAbove K p) (e : bar q = r)
    [q.1.asIdeal.LiesOver v.asIdeal] [r.1.asIdeal.LiesOver v.asIdeal]
    (hfix : ∀ a : F, c (algebraMap F K a) = algebraMap F K a) (s : v.adicCompletion F) :
    completedConjTo q r e (FiniteExtension.completionMap v r.1 s) =
      FiniteExtension.completionMap v q.1 s := by
  subst r
  exact completedConj_completionMap v q hfix s

omit [NumberField E] in
theorem completedConjTo_comp (q r s : FinitePlacesAbove K p) (e : bar q = r) (f : bar r = s)
    (g : s = q) (x : L s) :
    completedConjTo q r e (completedConjTo r s f x) = (g ▸ x : L q) := by
  subst g
  have h := (denseRange_algebraMap K s.1).equalizer
    ((continuous_completedConjTo s r e).comp (continuous_completedConjTo r s f))
    continuous_id (by
      funext a
      change completedConjTo s r e (completedConjTo r s f (algebraMap K (L s) a)) =
        algebraMap K (L s) a
      rw [completedConjTo_algebraMap (E := E), completedConjTo_algebraMap (E := E)]
      exact congrArg (algebraMap K (L s)) (cmConjugation_involutive E K a))
  exact congrFun h x

omit [NumberField E] in
theorem completedConj_cycle (x : ∀ q : FinitePlacesAbove K p, L q) (q : FinitePlacesAbove K p) :
    completedConj (E := E) q (completedConj (E := E) (bar q) (x (bar (bar q)))) = x q := by
  have cast_apply (s : FinitePlacesAbove K p) (e : s = q) : (e ▸ x s : L q) = x q := by
    subst s
    rfl
  exact (completedConjTo_comp q (bar q) (bar (bar q)) rfl rfl
    (placeConj_placeConj p q) _).trans (cast_apply _ _)

variable {A : Type*} [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  (σ : SecondKindInvolution E K A)

/-- Conjugation on coefficients and the original involution on the algebra give an
additive equivalence between the factors at conjugate places. -/
def tensorConj (q : FinitePlacesAbove K p) : (L (bar q) ⊗[K] A) ≃+ (L q ⊗[K] A) := by
  let : RingHomInvPair (c).toRingHom (c).symm.toRingHom := RingHomInvPair.of_ringEquiv c
  let : RingHomInvPair (c).symm.toRingHom (c).toRingHom := RingHomInvPair.of_ringEquiv_symm c
  let j := completedConj (E := E) q
  let l : L (bar q) ≃ₛₗ[(c).toRingHom] L q :=
    { j.toAddEquiv with
      map_smul' := fun r x => by
        change j (r • x) = c r • j x
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, completedConj_algebraMap] }
  let a : A ≃ₛₗ[(c).toRingHom] A :=
    { toFun := σ.involution
      invFun := σ.involution
      left_inv := σ.involution.involutive
      right_inv := σ.involution.involutive
      map_add' := σ.involution.apply_add
      map_smul' := fun r x => by
        change σ.involution (r • x) = c r • σ.involution x
        rw [Algebra.smul_def, σ.involution.apply_mul, σ.onCenter, Algebra.smul_def,
          Algebra.commutes]
        rfl }
  exact (TensorProduct.congr l a).toAddEquiv

omit [NumberField E] [IsScalarTower E K A] in
@[simp] theorem tensorConj_tmul (q : FinitePlacesAbove K p) (s : L (bar q)) (a : A) :
    tensorConj σ q (s ⊗ₜ[K] a) = completedConj (E := E) q s ⊗ₜ[K] σ.involution a := rfl

omit [NumberField E] [IsScalarTower E K A] in
@[simp] theorem tensorConj_symm_tmul (q : FinitePlacesAbove K p) (s : L q) (a : A) :
    (tensorConj σ q).symm (s ⊗ₜ[K] a) =
      (completedConj (E := E) q).symm s ⊗ₜ[K] σ.involution a := rfl

omit [NumberField E] [IsScalarTower E K A] in
theorem tensorConj_one (q : FinitePlacesAbove K p) : tensorConj σ q 1 = 1 := by
  simp [Algebra.TensorProduct.one_def]

omit [NumberField E] [IsScalarTower E K A] in
theorem tensorConj_mul (q : FinitePlacesAbove K p) (x y : L (bar q) ⊗[K] A) :
    tensorConj σ q (x * y) = tensorConj σ q y * tensorConj σ q x := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [add_mul, mul_add, map_add, hx, hx']
  | tmul s a =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [add_mul, mul_add, map_add, hy, hy']
    | tmul t b => simp only [Algebra.TensorProduct.tmul_mul_tmul, tensorConj_tmul,
        map_mul, σ.involution.apply_mul, mul_comm (completedConj (E := E) q s)]

/-- The additive conjugation map with its source indexed by a specified conjugate place. -/
def tensorConjTo (q r : FinitePlacesAbove K p) (e : bar q = r) :
    (L r ⊗[K] A) ≃+ (L q ⊗[K] A) := e ▸ tensorConj σ q

omit [NumberField E] [IsScalarTower E K A] in
@[simp] theorem tensorConjTo_tmul (q r : FinitePlacesAbove K p) (e : bar q = r)
    (s : L r) (a : A) :
    tensorConjTo σ q r e (s ⊗ₜ[K] a) = completedConjTo q r e s ⊗ₜ[K] σ.involution a := by
  subst r
  exact tensorConj_tmul σ q s a

omit [NumberField E] [IsScalarTower E K A] in
theorem tensorConjTo_one (q r : FinitePlacesAbove K p) (e : bar q = r) :
    tensorConjTo σ q r e 1 = 1 := by
  subst r
  exact tensorConj_one σ q

omit [NumberField E] [IsScalarTower E K A] in
theorem tensorConjTo_mul (q r : FinitePlacesAbove K p) (e : bar q = r) (x y : L r ⊗[K] A) :
    tensorConjTo σ q r e (x * y) = tensorConjTo σ q r e y * tensorConjTo σ q r e x := by
  subst r
  exact tensorConj_mul σ q x y

omit [NumberField E] [IsScalarTower E K A] in
theorem tensorConjTo_apply_family (q r : FinitePlacesAbove K p) (e : bar q = r)
    (x : ∀ s : FinitePlacesAbove K p, L s ⊗[K] A) :
    tensorConjTo σ q r e (x r) = tensorConj σ q (x (bar q)) := by
  subst r
  rfl

omit [NumberField E] in
theorem completedConjTo_apply_family (q r : FinitePlacesAbove K p) (e : bar q = r)
    (x : ∀ s : FinitePlacesAbove K p, L s) :
    completedConjTo q r e (x r) = completedConj (E := E) q (x (bar q)) := by
  subst r
  rfl

variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]

omit [IsScalarTower E K A] in
/-- The rational involution acts on the decomposition by the conjugate-place maps. -/
theorem placeTensorEquiv_involution (q : FinitePlacesAbove K p) (x : p.adicCompletion ℚ ⊗[ℚ] A) :
    PlaceTensor.placeTensorEquiv p A (σ.rationalInvolution.baseChange _ x) q =
      tensorConj σ q (PlaceTensor.placeTensorEquiv p A x (bar q)) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul s a =>
    have hfix (a : ℚ) : c (algebraMap ℚ K a) = algebraMap ℚ K a :=
      DFunLike.congr_fun (RingHom.ext_rat ((c).toRingHom.comp (algebraMap ℚ K)) _) a
    rw [AlgebraInvolution.baseChange_tmul, PlaceTensor.placeTensorEquiv_tmul,
      PlaceTensor.placeTensorEquiv_tmul, tensorConj_tmul,
      completedConj_completionMap p q (E := E) hfix]
    rfl

omit [IsScalarTower E K A] in
theorem tensorConj_cycle (x : ∀ q : FinitePlacesAbove K p, L q ⊗[K] A)
    (q : FinitePlacesAbove K p) :
    tensorConj σ q (tensorConj σ (bar q) (x (bar (bar q)))) = x q := by
  obtain ⟨z, rfl⟩ := (PlaceTensor.placeTensorEquiv (K := K) p A).surjective x
  rw [← placeTensorEquiv_involution σ (bar q) z, ← placeTensorEquiv_involution,
    AlgebraInvolution.apply_apply]

variable {ι : Type*} [Fintype ι] (b : Basis ι K A)

omit [NumberField E] [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] in
/-- Integral coordinates for the involution of the original basis vectors ensure that the
conjugate-place map and its inverse identify the two completed lattices. -/
theorem tensorConj_integral_iff (q : FinitePlacesAbove K p)
    (h : ∀ i j, algebraMap K (L q) (b.repr (σ.involution (b i)) j) ∈ q.1.adicCompletionIntegers K)
    (hbar : ∀ i j, algebraMap K (L (bar q)) (b.repr (σ.involution (b i)) j) ∈
      (bar q).1.adicCompletionIntegers K) (x : L (bar q) ⊗[K] A) :
    HasIntegralCoordinates b q.1 (tensorConj σ q x) ↔ HasIntegralCoordinates b (bar q).1 x := by
  classical
  have transport (r s : FinitePlacesAbove K p) (f : (L r ⊗[K] A) ≃+ (L s ⊗[K] A))
      (j : L r ≃+* L s) (hcomp : ∀ a z, f (a ⊗ₜ[K] z) = j a ⊗ₜ[K] σ.involution z)
      (hj : ∀ a ∈ r.1.adicCompletionIntegers K, j a ∈ s.1.adicCompletionIntegers K)
      (hs : ∀ i k, algebraMap K (L s) (b.repr (σ.involution (b i)) k) ∈ s.1.adicCompletionIntegers K)
      (y : L r ⊗[K] A) (hy : HasIntegralCoordinates b r.1 y) :
      HasIntegralCoordinates b s.1 (f y) := by
    have hy' : y = ∑ i, (b.baseChange (L r)).repr y i ⊗ₜ[K] b i := by
      simpa only [Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
        ((b.baseChange (L r)).sum_repr y).symm
    intro k
    change (b.baseChange (L s)).repr (f y) k ∈ s.1.adicCompletionIntegers K
    rw [hy']
    simp only [map_sum, Finsupp.finsetSum_apply, hcomp, Basis.baseChange_repr_tmul, Algebra.smul_def]
    let O := (s.1.adicCompletionIntegers K).toSubring
    change (∑ i, algebraMap K (L s) (b.repr (σ.involution (b i)) k) *
      j ((b.baseChange (L r)).repr y i)) ∈ O
    exact O.sum_mem fun i _ => O.mul_mem (hs i k) (hj ((b.baseChange (L r)).repr y i) (hy i))
  constructor
  · intro hx
    have hinv := transport q (bar q) (tensorConj σ q).symm (completedConj (E := E) q).symm
      (tensorConj_symm_tmul σ q) (fun a ha => (completedConj_integral (E := E) q _).mp
        (by rwa [RingEquiv.apply_symm_apply])) hbar _ hx
    rwa [AddEquiv.symm_apply_apply] at hinv
  · exact transport (bar q) q (tensorConj σ q) (completedConj (E := E) q) (tensorConj_tmul σ q)
      (fun a => (completedConj_integral (E := E) q a).mpr) h x

omit [NumberField E] [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] in
theorem tensorConjTo_integral_iff (q r : FinitePlacesAbove K p) (e : bar q = r)
    (hq : ∀ i j, algebraMap K (L q) (b.repr (σ.involution (b i)) j) ∈ q.1.adicCompletionIntegers K)
    (hr : ∀ i j, algebraMap K (L r) (b.repr (σ.involution (b i)) j) ∈ r.1.adicCompletionIntegers K)
    (x : L r ⊗[K] A) :
    HasIntegralCoordinates b q.1 (tensorConjTo σ q r e x) ↔ HasIntegralCoordinates b r.1 x := by
  subst r
  exact tensorConj_integral_iff σ b q hq hr x

end Langlands.Shimura.KottwitzUnramified
