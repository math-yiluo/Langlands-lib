import Langlands.BaseChange.Unitary.SimilitudeGlobalRealizationCyclic
import Langlands.Shimura.Unitary.NonsplitCompletionChart
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Trace.Basic

/-!
# Local quadratic centers in the similitude realization
-/

noncomputable section

open NumberField (IsTotallyReal IsTotallyComplex)
open Algebra Polynomial Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Shimura
open Langlands.Shimura.FiniteUnitary
open scoped FiniteExtension NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

section QuadraticField

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

/-- In characteristic zero a quadratic field extension has a generator whose square is
a nonsquare scalar. -/
theorem exists_nonsquare_quadratic_generator [CharZero K] {Q : Type}
    [Field Q] [Algebra K Q] [IsQuadraticExtension K Q] :
    ∃ (a : Kˣ) (z : Q), z ^ 2 = algebraMap K Q (a : K) ∧ ∀ x : K, x ^ 2 ≠ (a : K) := by
  have hdeg := IsQuadraticExtension.finrank_eq_two K Q
  obtain ⟨x, hx⟩ : ∃ x : Q, x ∉ Set.range (algebraMap K Q) := by
    by_contra! h
    have hdeg' := Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      ⟨(algebraMap K Q).injective, h⟩
    omega
  let t := Algebra.trace K Q x / 2
  let z := x - algebraMap K Q t
  have hz : z ∉ Set.range (algebraMap K Q) := by
    rintro ⟨s, hs⟩
    apply hx
    refine ⟨s + t, ?_⟩
    rw [map_add, hs, sub_add_cancel]
  have ht : Algebra.trace K Q z = 0 := by
    dsimp [z]
    rw [map_sub, Algebra.trace_algebraMap, hdeg, two_smul]
    dsimp [t]
    ring
  let a := -Algebra.norm K z
  have hroot : z ^ 2 = algebraMap K Q a := by
    rw [IsQuadraticExtension.sq_eq_trace_smul_sub_norm K, ht, zero_smul, zero_sub, map_neg]
  have hns (s : K) : s ^ 2 ≠ a := by
    intro hs
    have he : z ^ 2 = (algebraMap K Q s) ^ 2 := by rw [← map_pow, hs, hroot]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
    · exact hz ⟨s, he.symm⟩
    · exact hz ⟨-s, (map_neg _ _).trans he.symm⟩
  have ha : a ≠ 0 := fun h => hns 0 (by rw [h]; simp)
  exact ⟨Units.mk0 a ha, z, hroot, hns⟩

private def quadraticRootEval (a : K) (z : A) (hz : z ^ 2 = algebraMap K A a) :
    AdjoinRoot (X ^ 2 - C a) →ₐ[K] A :=
  AdjoinRoot.liftAlgHom (X ^ 2 - C a) (Algebra.ofId K A) z (by simpa using sub_eq_zero.mpr hz)

@[simp]
private theorem quadraticRootEval_root (a : K) (z : A) (hz : z ^ 2 = algebraMap K A a) :
    quadraticRootEval a z hz (AdjoinRoot.root (X ^ 2 - C a)) = z :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private def quadraticRootEquiv [Nontrivial A] (hA : Module.finrank K A = 2)
    {a : K} (ha : ∀ x : K, x ^ 2 ≠ a) (z : A) (hz : z ^ 2 = algebraMap K A a) :
    AdjoinRoot (X ^ 2 - C a) ≃ₐ[K] A := by
  let p := X ^ 2 - C a
  have hirr : Irreducible p := X_pow_sub_C_irreducible_of_prime Nat.prime_two ha
  letI : Fact (Irreducible p) := ⟨hirr⟩
  let f := quadraticRootEval a z hz
  have hr : Module.finrank K (AdjoinRoot p) = 2 := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_sub_C
  letI : FiniteDimensional K (AdjoinRoot p) := .of_finrank_pos (by rw [hr]; decide)
  letI : FiniteDimensional K A := .of_finrank_pos (by rw [hA]; decide)
  have hinj : Function.Injective f := f.injective
  exact AlgEquiv.ofBijective f ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hr.trans hA.symm) (f := f.toLinearMap)).mp hinj⟩

@[simp]
private theorem quadraticRootEquiv_root [Nontrivial A] (hA : Module.finrank K A = 2)
    {a : K} (ha : ∀ x : K, x ^ 2 ≠ a) (z : A) (hz : z ^ 2 = algebraMap K A a) :
    quadraticRootEquiv hA ha z hz (AdjoinRoot.root (X ^ 2 - C a)) = z :=
  quadraticRootEval_root a z hz

private theorem quadraticRoot_algHom_ext [Nontrivial A] (hA : Module.finrank K A = 2)
    {a : K} (ha : ∀ x : K, x ^ 2 ≠ a) {z : A} (hz : z ^ 2 = algebraMap K A a)
    {B : Type} [CommRing B] [Algebra K B] {f g : A →ₐ[K] B} (h : f z = g z) :
    f = g := by
  let e := quadraticRootEquiv hA ha z hz
  have he : f.comp e.toAlgHom = g.comp e.toAlgHom := by
    apply AdjoinRoot.algHom_ext
    simpa [e] using h
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  exact DFunLike.congr_fun he y

private def involutionAlgHom (c : AlgebraInvolution K A) : A →ₐ[K] A where
  toFun := c
  map_one' := c.apply_one
  map_zero' := c.apply_zero
  map_add' := c.apply_add
  map_mul' x y := (c.apply_mul x y).trans (mul_comm _ _)
  commutes' := c.apply_algebraMap

private theorem involution_eq_neg_of_nonsquare {Q : Type} [Field Q] [Algebra K Q]
    [IsQuadraticExtension K Q] {a : K} (ha : ∀ x : K, x ^ 2 ≠ a)
    {z : Q} (hz : z ^ 2 = algebraMap K Q a) (c : AlgebraInvolution K Q)
    (hc : ∃ x, c x ≠ x) : c z = -z := by
  let f := involutionAlgHom c
  have hpow : c z ^ 2 = z ^ 2 := by
    change f z ^ 2 = z ^ 2
    rw [← map_pow, hz, f.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hpow with he | he
  · have hh : f = AlgHom.id K Q := quadraticRoot_algHom_ext
      (IsQuadraticExtension.finrank_eq_two K Q) ha hz he
    obtain ⟨x, hx⟩ := hc
    exact False.elim (hx (DFunLike.congr_fun hh x))
  · exact he

end QuadraticField

section Completion

variable {k M : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  (v : FinitePlace k)

local notation "K" => FiniteCompletion k v
local notation "T" => LocalCenter k M v

omit [IsTotallyReal k] [IsTotallyComplex M] in
private theorem localCenter_finrank : Module.finrank K T = 2 :=
  Module.finrank_baseChange.trans (IsQuadraticExtension.finrank_eq_two k M)

omit [IsTotallyReal k] [NumberField M] [IsTotallyComplex M] [IsQuadraticExtension k M] in
private theorem localCenter_root {a : k} {z : M} (hz : z ^ 2 = algebraMap k M a) :
    ((1 : K) ⊗ₜ[k] z) ^ 2 = algebraMap K T (algebraMap k K a) := by
  let f : M →ₐ[k] T := Algebra.TensorProduct.includeRight
  change f z ^ 2 = _
  rw [← map_pow, hz, f.commutes, IsScalarTower.algebraMap_apply k K T]

/-- A nonsquare radicand after completion identifies the completed center with any
quadratic field containing a square root of the radicand. -/
def localCenterEquiv_of_nonsquare {a : k} {z : M} (hz : z ^ 2 = algebraMap k M a)
    {Q : Type} [Field Q] [Algebra K Q] [IsQuadraticExtension K Q]
    (ha : ∀ x : K, x ^ 2 ≠ algebraMap k K a)
    (q : Q) (hq : q ^ 2 = algebraMap K Q (algebraMap k K a)) : T ≃ₐ[K] Q := by
  letI : Nontrivial T := Module.nontrivial_of_finrank_pos (R := K)
    (by rw [localCenter_finrank v]; decide)
  let f := quadraticRootEquiv (localCenter_finrank v) ha _ (localCenter_root v hz)
  let g := quadraticRootEquiv (IsQuadraticExtension.finrank_eq_two K Q) ha q hq
  exact f.symm.trans g

private theorem false_of_pairEquiv {R Q : Type} [Field R] [Field Q] [Algebra R Q]
    (f : (R × R) ≃ₐ[R] Q) : False := by
  have hm : f (1, 0) * f (0, 1) = 0 := by rw [← map_mul]; simp
  rcases mul_eq_zero.mp hm with hm | hm
  · exact one_ne_zero (congrArg Prod.fst (f.injective (hm.trans (map_zero f).symm)))
  · exact one_ne_zero (congrArg Prod.snd (f.injective (hm.trans (map_zero f).symm)))

/-- A local field chart excludes a split CM place. -/
theorem not_isSplitPlace_of_fieldChart {Q : Type} [Field Q] [Algebra K Q]
    (e : T ≃ₐ[K] Q) : ¬ IsSplitPlace k M v := by
  rintro ⟨h⟩
  exact false_of_pairEquiv (h.equiv.symm.trans e)

/-- A nonzero square radicand after completion splits the CM center. -/
theorem isSplitPlace_of_square {a : k} {z : M} (hz : z ^ 2 = algebraMap k M a)
    (ha : ∀ x : k, x ^ 2 ≠ a) (r : K) (hr : r ^ 2 = algebraMap k K a) (hr₀ : r ≠ 0) :
    IsSplitPlace k M v := by
  let e := quadraticRootEquiv (IsQuadraticExtension.finrank_eq_two k M) ha z hz
  let φ := (quadraticRootEval a r hr).comp e.symm.toAlgHom
  let ψ := (quadraticRootEval a (-r) (by rwa [neg_sq])).comp e.symm.toAlgHom
  have hroot : e.symm z = AdjoinRoot.root (X ^ 2 - C a) :=
    e.symm_apply_eq.mpr (quadraticRootEquiv_root _ _ _ _).symm
  have hφ : φ z = r := by simp [φ, hroot]
  have hψ : ψ z = -r := by simp [ψ, hroot]
  let f : T →ₐ[K] K × K :=
    (Algebra.TensorProduct.lift (AlgHom.id K K) φ (fun _ _ => mul_comm ..)).prod
      (Algebra.TensorProduct.lift (AlgHom.id K K) ψ (fun _ _ => mul_comm ..))
  have hδ : r - -r ≠ 0 := by
    rw [sub_neg_eq_add, ← two_mul]
    have htwo : (2 : K) ≠ 0 := by
      simpa only [map_ofNat, map_zero] using
        (algebraMap k K).injective.ne (two_ne_zero : (2 : k) ≠ 0)
    exact mul_ne_zero htwo hr₀
  have hsurj : Function.Surjective f := by
    rintro ⟨s, t⟩
    let b := (s - t) / (r - -r)
    refine ⟨(s - b * r) ⊗ₜ[k] (1 : M) + b ⊗ₜ[k] z, ?_⟩
    apply Prod.ext
    · change (s - b * r) * φ 1 + b * φ z = s
      rw [map_one, mul_one, hφ, sub_add_cancel]
    · change (s - b * r) * ψ 1 + b * ψ z = t
      rw [map_one, mul_one, hψ]
      have hb : b * (r - -r) = s - t := div_mul_cancel₀ _ hδ
      linear_combination -hb
  let e' := AlgEquiv.ofBijective f (OrzechProperty.bijective_of_surjective_of_finrank_le
    f.toLinearMap hsurj (by rw [localCenter_finrank v, Module.finrank_prod, Module.finrank_self]))
  by_contra hn
  exact false_of_pairEquiv (e'.symm.trans (nonsplitCompletionCenterEquiv v hn))

/-- An algebra chart with a quadratic field identifies the completed CM conjugation
with the nonidentity involution of that field. -/
theorem localCenterEquiv_conjugation {Q : Type} [Field Q] [Algebra K Q]
    [IsQuadraticExtension K Q] (e : T ≃ₐ[K] Q)
    (c : AlgebraInvolution K Q) (hc : ∃ x, c x ≠ x) (x : T) :
    e (localConjugation k M v x) = c (e x) := by
  let : CharZero K := Algebra.charZero_of_charZero k K
  let d := (localConjugation k M v).transport e
  have hd : ∃ y, d y ≠ y := by
    obtain ⟨y, hy⟩ := exists_localConjugation_ne («K» := M) v
    exact ⟨e y, fun h => hy (e.injective (by simpa [d] using h))⟩
  obtain ⟨a, z, hz, ha⟩ := exists_nonsquare_quadratic_generator («K» := K) (Q := Q)
  have he : involutionAlgHom d = involutionAlgHom c := quadraticRoot_algHom_ext
    (IsQuadraticExtension.finrank_eq_two K Q) ha hz
    ((involution_eq_neg_of_nonsquare ha hz d hd).trans
      (involution_eq_neg_of_nonsquare ha hz c hc).symm)
  have hx : d (e x) = c (e x) := DFunLike.congr_fun he (e x)
  exact (AlgebraInvolution.transport_equiv _ e x).symm.trans hx

end Completion

end Langlands.BaseChange.Unitary
