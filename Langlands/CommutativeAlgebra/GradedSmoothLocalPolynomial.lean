import Langlands.CommutativeAlgebra.GradedLineCotangent
import Langlands.CommutativeAlgebra.GradedFormallySmoothPolynomial
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.LocalRing.Module

/-! # Positively graded formally smooth algebras over a local domain are polynomial

Let `R` be a Noetherian local domain and `A` a finitely generated, formally smooth
`R`-algebra with a `ℤ`-grading (an `IsGrading` coaction) that has no components of negative
degree and whose degree-zero component is given by an augmentation `ε : A →ₐ[R] R`.
`exists_homogeneous_aeval_bijective_of_formallySmooth` proves that `A` is the polynomial
algebra over `R` on finitely many homogeneous elements of positive degree.

The graded pieces of `I / I²`, for `I = ker ε`, are retracts of `R ⊗[A] Ω[A⁄R]`, hence
projective and so free over the local ring `R`. Homogeneous lifts of bases generate `A` by
induction on the degree, and `aeval_injective_of_ker_le_sq` shows that a surjection from a
polynomial ring over a Noetherian domain onto a formally smooth algebra, with kernel in the
square of the ideal of variables, is injective. -/

noncomputable section

universe u

open MvPolynomial
open scoped TensorProduct

namespace Langlands.CommutativeAlgebra.GradedLine

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
  {c : A →+* LaurentPolynomial A} (hc : IsGrading R c)

/-- The component of a product is the sum of the products of components. -/
theorem comp_mul (n : ℤ) (a b : A) :
    comp hc n (a * b) = ∑ p ∈ (c a).coeff.support, comp hc p a * comp hc (n - p) b := by
  conv_lhs => rw [← sum_comp hc a]
  rw [Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun p _ => comp_mul_of_mem hc (comp_mem_homog hc p a) n b

/-! ### Polynomial algebras -/

section Injectivity

variable {k C σ : Type*} [CommRing k] [CommRing C] [Algebra k C]

/-- A polynomial whose constant and linear coefficients vanish lies in the square of the
ideal of variables. -/
theorem mem_idealOfVars_sq_of_coeff (f : MvPolynomial σ k) (h0 : f.coeff 0 = 0)
    (h1 : ∀ i, f.coeff (Finsupp.single i 1) = 0) : f ∈ idealOfVars σ k ^ 2 := by
  rw [mem_pow_idealOfVars_iff']
  intro m hm
  by_cases hm0 : m = 0
  · rw [hm0, h0]
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h
    push Not at h
    exact hm0 (Finsupp.ext h)
  have hmi : m = Finsupp.single i 1 := by
    refine Langlands.Algebra.GradedFormallySmooth.eq_single_of_weight_le (w := fun _ => 1)
      (fun _ => Nat.one_pos) hi ?_
    rw [← Finsupp.degree_eq_weight_one]
    omega
  rw [hmi, h1]

variable [IsDomain k] [IsNoetherianRing k] [Finite σ]

/-- A surjection from a polynomial ring over a Noetherian domain onto a formally smooth
algebra whose kernel lies in the square of the ideal of variables is injective. -/
theorem aeval_injective_of_ker_le_sq [Algebra.FormallySmooth k C] {x : σ → C}
    (hsurj : Function.Surjective (aeval x : MvPolynomial σ k →ₐ[k] C))
    (hK : RingHom.ker (aeval x : MvPolynomial σ k →ₐ[k] C) ≤ idealOfVars σ k ^ 2) :
    Function.Injective (aeval x : MvPolynomial σ k →ₐ[k] C) := by
  set φ : MvPolynomial σ k →ₐ[k] C := aeval x with hφ_def
  set K := RingHom.ker φ with hK_def
  set I := idealOfVars σ k with hI_def
  let ψ : (MvPolynomial σ k ⧸ K ^ 2) →ₐ[k] C :=
    Ideal.Quotient.liftₐ (K ^ 2) φ fun a ha =>
      RingHom.mem_ker.1 (Ideal.pow_le_self two_ne_zero ha)
  have hψ : ∀ p, ψ (Ideal.Quotient.mk _ p) = φ p := fun p => rfl
  have hψsurj : Function.Surjective ψ := fun c => by
    obtain ⟨p, rfl⟩ := hsurj c
    exact ⟨Ideal.Quotient.mk _ p, hψ p⟩
  have hnil : IsNilpotent (RingHom.ker (ψ : MvPolynomial σ k ⧸ K ^ 2 →+* C)) := by
    refine ⟨2, ?_⟩
    rw [Submodule.zero_eq_bot, eq_bot_iff]
    have hle : RingHom.ker (ψ : MvPolynomial σ k ⧸ K ^ 2 →+* C) ≤
        K.map (Ideal.Quotient.mk (K ^ 2)) := by
      intro q hq
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact Ideal.mem_map_of_mem _ (RingHom.mem_ker.2 ((hψ p).symm.trans (RingHom.mem_ker.1 hq)))
    calc RingHom.ker (ψ : MvPolynomial σ k ⧸ K ^ 2 →+* C) ^ 2 ≤
          (K.map (Ideal.Quotient.mk (K ^ 2))) ^ 2 := Ideal.pow_right_mono hle 2
      _ = (K ^ 2).map (Ideal.Quotient.mk (K ^ 2)) := (Ideal.map_pow _ _ _).symm
      _ = ⊥ := Ideal.map_quotient_self _
      _ ≤ ⊥ := le_rfl
  let s : C →ₐ[k] MvPolynomial σ k ⧸ K ^ 2 :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k C) ψ hψsurj hnil
  have hs : ∀ c, ψ (s c) = c := fun c =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k C) ψ hψsurj hnil c
  choose y hy using fun i => Ideal.Quotient.mk_surjective (I := K ^ 2) (s (x i))
  let τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k := aeval y
  have hφτ : φ.comp τ = φ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    change φ (aeval y (X i)) = φ (X i)
    rw [aeval_X, ← hψ, hy, hs, hφ_def, aeval_X]
  have hmkτ : (Ideal.Quotient.mkₐ k (K ^ 2)).comp τ = s.comp φ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    change Ideal.Quotient.mk _ (aeval y (X i)) = s (φ (X i))
    rw [aeval_X, hy, hφ_def, aeval_X]
  have hτK : ∀ f ∈ K, τ f ∈ K ^ 2 := fun f hf => by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have := AlgHom.congr_fun hmkτ f
    change Ideal.Quotient.mk _ (τ f) = s (φ f) at this
    rw [this, RingHom.mem_ker.1 hf, map_zero]
  have hτsub : ∀ a, τ a - a ∈ K := fun a => by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact AlgHom.congr_fun hφτ a
  have hKI : K ≤ I := hK.trans (Ideal.pow_le_self two_ne_zero)
  have hτI : ∀ b ∈ I, τ b ∈ I := fun b hb => by
    have := I.add_mem hb (hKI (hτsub b))
    rwa [add_sub_cancel] at this
  have hsq : ∀ f ∈ I * I, τ f - f ∈ I * K := fun f hf => by
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun p q hp hq => ?_)
    · have : τ (a * b) - a * b = τ b * (τ a - a) + a * (τ b - b) := by
        rw [map_mul]; ring
      rw [this]
      exact add_mem (Ideal.mul_mem_mul (hτI b hb) (hτsub a)) (Ideal.mul_mem_mul ha (hτsub b))
    · rw [map_add, add_sub_add_comm]
      exact add_mem hp hq
  have hKle : K ≤ I • K := by
    intro f hf
    rw [Ideal.smul_eq_mul]
    have h1 := hsq f (by rw [← pow_two]; exact hK hf)
    have h2 : τ f ∈ I * K := by
      have := hτK f hf
      rw [pow_two] at this
      exact Ideal.mul_mono_left hKI this
    have := sub_mem h2 h1
    rwa [sub_sub_cancel] at this
  obtain ⟨r, hrI, hr⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I K
    (IsNoetherian.noetherian K) hKle
  have hr1 : (1 : MvPolynomial σ k) - r ≠ 0 := by
    intro h
    have h0 := (mem_pow_idealOfVars_iff' 1 r).1 (by rwa [pow_one]) 0 (by simp)
    rw [← sub_eq_zero.1 h, ← MvPolynomial.constantCoeff_eq, map_one] at h0
    exact one_ne_zero h0
  refine (injective_iff_map_eq_zero φ).2 fun f hf => ?_
  have hfK : f ∈ K := RingHom.mem_ker.2 hf
  have : (1 - r) * f = 0 := by
    rw [sub_mul, one_mul, ← smul_eq_mul, hr f hfK, sub_self]
  exact (mul_eq_zero.1 this).resolve_left hr1

end Injectivity

section Augmentation

variable (ε : A →ₐ[R] R) (hε : ∀ a, comp hc 0 a = algebraMap R A (ε a))

include hε in
/-- Elements of the augmentation ideal have vanishing degree-zero component. -/
theorem comp_zero_of_mem_ker {a : A} (ha : a ∈ RingHom.ker ε) : comp hc 0 a = 0 := by
  rw [hε a, RingHom.mem_ker.1 ha, map_zero]

include hε in
/-- The augmentation ideal is a graded ideal. -/
theorem comp_mem_ker (n : ℤ) {a : A} (ha : a ∈ RingHom.ker ε) :
    comp hc n a ∈ RingHom.ker ε := by
  by_cases hn : n = 0
  · subst hn
    rw [comp_zero_of_mem_ker hc ε hε ha]
    exact zero_mem _
  · exact RingHom.mem_ker.2
      (augmentation_eq_zero_of_homogeneous hc ε hε hn (comp_mem_homog hc n a))

include hε in
/-- The square of the augmentation ideal is a graded ideal. -/
theorem comp_mem_sq (n : ℤ) {a : A} (ha : a ∈ RingHom.ker ε ^ 2) :
    comp hc n a ∈ RingHom.ker ε ^ 2 := by
  rw [pow_two] at ha ⊢
  refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · rw [comp_mul hc]
    exact Ideal.sum_mem _ fun p _ =>
      Ideal.mul_mem_mul (comp_mem_ker hc ε hε p hx) (comp_mem_ker hc ε hε _ hy)
  · rw [map_add]
    exact add_mem hx hy

/-- The homogeneous elements of degree `d` lying in the square of the augmentation ideal. -/
def sqHomog (d : ℤ) : Submodule R (homog hc d) :=
  ((RingHom.ker ε ^ 2).restrictScalars R).comap (homog hc d).subtype

/-- Membership in `sqHomog` is membership of the underlying element in `I²`. -/
theorem mem_sqHomog {d : ℤ} {x : homog hc d} :
    x ∈ sqHomog hc ε d ↔ (x : A) ∈ RingHom.ker ε ^ 2 :=
  Iff.rfl

/-- The degree `d` part of the cotangent space `I / I²` of the augmentation ideal `I`. -/
abbrev CotangentDegree (d : ℤ) : Type u :=
  homog hc d ⧸ sqHomog hc ε d

end Augmentation

section Cotangent

variable [Algebra A R] [IsScalarTower R A R]
  (hε : ∀ a, comp hc 0 a = algebraMap R A (algebraMap A R a))

local notation "ε" => IsScalarTower.toAlgHom R A R

local instance cotangentDegreeModule (d : ℤ) : Module A (CotangentDegree hc ε d) :=
  Module.compHom (CotangentDegree hc ε d) (algebraMap A R)

local instance cotangentDegreeTower (d : ℤ) : IsScalarTower A R (CotangentDegree hc ε d) :=
  ⟨fun a r x => by
    rw [Algebra.smul_def]
    change (algebraMap A R a * r) • x = algebraMap A R a • r • x
    exact mul_smul _ _ _⟩

local instance cotangentDegreeBaseTower (d : ℤ) : IsScalarTower R A (CotangentDegree hc ε d) :=
  IsScalarTower.of_algebraMap_smul fun r x => by
    change algebraMap A R (algebraMap R A r) • x = r • x
    rw [← IsScalarTower.algebraMap_apply R A R, Algebra.algebraMap_self, RingHom.id_apply]

include hε in
/-- The degree-`d` component followed by reduction modulo the square of the augmentation
ideal is a derivation for the augmentation module structure. -/
def cotangentDerivation {d : ℤ} (hd : d ≠ 0) : Derivation R A (CotangentDegree hc ε d) where
  toLinearMap := (sqHomog hc ε d).mkQ ∘ₗ
    (comp hc d).codRestrict (homog hc d) (comp_mem_homog hc d)
  map_one_eq_zero' := by
    have h1 : comp hc d 1 = 0 := by
      simpa only [map_one, ite_eq_right hd] using comp_algebraMap hc d (1 : R)
    have h2 : (comp hc d).codRestrict (homog hc d) (comp_mem_homog hc d) 1 = 0 :=
      Subtype.ext h1
    rw [LinearMap.comp_apply, h2, map_zero]
  leibniz' a b := by
    change Submodule.Quotient.mk (p := sqHomog hc ε d) ⟨comp hc d (a * b), comp_mem_homog hc d _⟩ =
      algebraMap A R a •
          Submodule.Quotient.mk (p := sqHomog hc ε d) ⟨comp hc d b, comp_mem_homog hc d _⟩ +
        algebraMap A R b •
          Submodule.Quotient.mk (p := sqHomog hc ε d) ⟨comp hc d a, comp_mem_homog hc d _⟩
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_add, Submodule.Quotient.eq, mem_sqHomog]
    set a' := a - algebraMap R A (algebraMap A R a)
    set b' := b - algebraMap R A (algebraMap A R b)
    have hεa : ∀ x : A, x - algebraMap R A (algebraMap A R x) ∈ RingHom.ker ε := fun x => by
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, IsScalarTower.coe_toAlgHom',
        Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    have hprod : a' * b' ∈ RingHom.ker ε ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (hεa a) (hεa b)
    have hab : a * b = a' * b' + algebraMap A R a • b + algebraMap A R b • a -
        algebraMap R A (algebraMap A R a * algebraMap A R b) := by
      simp only [a', b', Algebra.smul_def, map_mul]
      ring
    have key : comp hc d (a * b) -
        (algebraMap A R a • comp hc d b + algebraMap A R b • comp hc d a) =
        comp hc d (a' * b') := by
      rw [hab, map_sub, map_add, map_add, map_smul, map_smul, comp_algebraMap, ite_eq_right hd]
      abel
    change comp hc d (a * b) - (algebraMap A R a • comp hc d b + algebraMap A R b • comp hc d a)
      ∈ _
    rw [key]
    exact comp_mem_sq hc ε hε d hprod

omit [IsScalarTower R A R] in
/-- In `R ⊗[A] Ω[A⁄R]`, multiplying a differential by an element of the augmentation ideal
gives zero. -/
theorem tmul_D_eq_zero_aux {a : A} (ha : algebraMap A R a = 0) (w : KaehlerDifferential R A) :
    (1 : R) ⊗ₜ[A] (a • w) = 0 := by
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, ha, mul_one, TensorProduct.zero_tmul]

/-- The class of `1 ⊗ dx` vanishes on the square of the augmentation ideal. -/
theorem tmul_D_eq_zero {x : A} (hx : x ∈ RingHom.ker ε ^ 2) :
    (1 : R) ⊗ₜ[A] KaehlerDifferential.D R A x = 0 := by
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x y hx hy => ?_)
  · have ha' : algebraMap A R a = 0 := RingHom.mem_ker.1 ha
    have hb' : algebraMap A R b = 0 := RingHom.mem_ker.1 hb
    rw [Derivation.leibniz, TensorProduct.tmul_add, tmul_D_eq_zero_aux ha',
      tmul_D_eq_zero_aux hb', add_zero]
  · rw [map_add, TensorProduct.tmul_add, hx, hy, add_zero]

/-- The degree-`d` part of `I / I²` maps to the cotangent module `R ⊗[A] Ω[A⁄R]`. -/
def cotangentDegreeToTensor (d : ℤ) :
    CotangentDegree hc ε d →ₗ[R] R ⊗[A] KaehlerDifferential R A :=
  (sqHomog hc ε d).liftQ (degreeToCotangent hc d) fun x hx => by
    rw [LinearMap.mem_ker]
    exact tmul_D_eq_zero hx

/-- The retraction of `cotangentDegreeToTensor` induced by the derivation. -/
def tensorToCotangentDegree {d : ℤ} (hd : d ≠ 0) :
    R ⊗[A] KaehlerDifferential R A →ₗ[R] CotangentDegree hc ε d :=
  (cotangentDerivation hc hε hd).liftKaehlerDifferential.liftBaseChange R

/-- The degree-`d` part of `I / I²` is a retract of `R ⊗[A] Ω[A⁄R]`. -/
theorem tensorToCotangentDegree_comp {d : ℤ} (hd : d ≠ 0) :
    (tensorToCotangentDegree hc hε hd).comp (cotangentDegreeToTensor hc d) = LinearMap.id := by
  apply Submodule.linearMap_qext
  ext x
  change (cotangentDerivation hc hε hd).liftKaehlerDifferential.liftBaseChange R
    ((1 : R) ⊗ₜ KaehlerDifferential.D R A (x : A)) = Submodule.Quotient.mk x
  rw [LinearMap.liftBaseChange_one_tmul, Derivation.liftKaehlerDifferential_comp_D]
  change Submodule.Quotient.mk _ = _
  congr 1
  exact Subtype.ext (comp_self hc x.2)

include hε in
/-- Over a formally smooth algebra each graded piece of `I / I²` is projective. -/
theorem projective_cotangentDegree [Algebra.FormallySmooth R A] {d : ℤ} (hd : d ≠ 0) :
    Module.Projective R (CotangentDegree hc ε d) :=
  Module.Projective.of_split (cotangentDegreeToTensor hc d) (tensorToCotangentDegree hc hε hd)
    (tensorToCotangentDegree_comp hc hε hd)

omit [IsScalarTower R A R] in
include hε in
/-- Degree-zero components are scalars. -/
theorem coeff_zero_mem_range (a : A) : (c a).coeff 0 ∈ Set.range (algebraMap R A) :=
  ⟨_, (hε a).symm⟩

include hε in
/-- Over a local ring, each graded piece of `I / I²` of a finitely generated, formally smooth,
positively graded algebra is a finite free module. -/
theorem free_cotangentDegree [IsLocalRing R] [Algebra.FiniteType R A]
    [Algebra.FormallySmooth R A] (hneg : ∀ a, ∀ n < 0, (c a).coeff n = 0) {d : ℤ} (hd : d ≠ 0) :
    Module.Free R (CotangentDegree hc ε d) ∧ Module.Finite R (CotangentDegree hc ε d) := by
  classical
  have := projective_cotangentDegree hc hε hd
  have : Module.Finite R (homog hc d) :=
    Module.Finite.iff_fg.2 (homog_fg hc hneg (coeff_zero_mem_range hc hε) d)
  exact ⟨Module.free_of_flat_of_isLocalRing, inferInstance⟩

include hε in
/-- The main theorem, for an augmentation given as the structure map of an `A`-algebra
structure on `R`. Homogeneous lifts of bases of the graded pieces of `I / I²` in degrees up
to a bound for the degrees of a finite generating set generate `A`, by induction on the
degree, and the resulting surjection from the polynomial ring is injective by
`aeval_injective_of_ker_le_sq`. -/
theorem exists_homogeneous_aeval_bijective_aux [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [Algebra.FiniteType R A] [Algebra.FormallySmooth R A]
    (hneg : ∀ a, ∀ n < 0, (c a).coeff n = 0) :
    ∃ (n : ℕ) (d : Fin n → ℕ) (y : Fin n → A), (∀ i, 0 < d i) ∧ (∀ i, y i ∈ homog hc (d i)) ∧
      Function.Bijective (MvPolynomial.aeval y : MvPolynomial (Fin n) R →ₐ[R] A) := by
  classical
  -- A finite basis of each positive graded piece of `I / I²`.
  have hfr : ∀ m : ℕ, Module.Free R (CotangentDegree hc ε ((m : ℤ) + 1)) ∧
      Module.Finite R (CotangentDegree hc ε ((m : ℤ) + 1)) := fun m =>
    free_cotangentDegree hc hε hneg (by omega)
  have hex : ∀ m : ℕ, ∃ n : ℕ,
      Nonempty (Module.Basis (Fin n) R (CotangentDegree hc ε ((m : ℤ) + 1))) := fun m => by
    have := (hfr m).1
    have := (hfr m).2
    exact ⟨_, ⟨Module.finBasis R (CotangentDegree hc ε ((m : ℤ) + 1))⟩⟩
  choose nb hb using hex
  let b := fun m => (hb m).some
  -- Homogeneous representatives of the basis vectors.
  have hrep : ∀ m (j : Fin (nb m)), ∃ x : homog hc ((m : ℤ) + 1),
      Submodule.Quotient.mk (p := sqHomog hc ε ((m : ℤ) + 1)) x = b m j :=
    fun m j => Submodule.Quotient.mk_surjective _ (b m j)
  choose rep hrep using hrep
  -- A bound for the degrees of the components of a finite set of generators.
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  set D : ℕ := s.sup fun a => (c a).coeff.support.sup Int.toNat with hD
  let ι := Σ m : Fin D, Fin (nb m)
  let yι : ι → A := fun p => (rep p.1 p.2 : A)
  let dι : ι → ℕ := fun p => (p.1 : ℕ) + 1
  have hy_mem : ∀ p : ι, yι p ∈ homog hc (dι p) := fun p => by
    have := (rep p.1 p.2).2
    simpa only [dι, Nat.cast_add, Nat.cast_one] using this
  have hy_ker : ∀ p : ι, yι p ∈ RingHom.ker ε := fun p =>
    RingHom.mem_ker.2 (augmentation_eq_zero_of_homogeneous hc ε hε
      (by simp only [dι]; omega) (hy_mem p))
  set S := Algebra.adjoin R (Set.range yι) with hS_def
  -- Every homogeneous element of degree at most `D` lies in the subalgebra generated.
  have hdeg : ∀ n : ℕ, n ≤ D → ∀ x ∈ homog hc (n : ℤ), x ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro hnD x hx
    rcases n with _ | m
    · rw [Nat.cast_zero] at hx
      have hx' : x = algebraMap R A (algebraMap A R x) := (comp_self hc hx).symm.trans (hε x)
      rw [hx']
      exact Subalgebra.algebraMap_mem S _
    · have hlow : ∀ (p : ℤ) (a : A), 0 < p → p ≤ m → comp hc p a ∈ S := by
        intro p a hp hpm
        refine ih p.toNat (by omega) (by omega) (comp hc p a) ?_
        rw [Int.toNat_of_nonneg hp.le]
        exact comp_mem_homog hc p a
      have hvan : ∀ (p : ℤ) (a : A), a ∈ RingHom.ker ε → p ≤ 0 → comp hc p a = 0 := by
        intro p a ha hp
        rcases hp.lt_or_eq with hp | rfl
        · exact hneg a p hp
        · exact comp_zero_of_mem_ker hc ε hε ha
      have hsq : ∀ w ∈ RingHom.ker ε ^ 2, comp hc ((m : ℤ) + 1) w ∈ S := by
        intro w hw
        rw [pow_two] at hw
        refine Submodule.mul_induction_on hw (fun a ha a' ha' => ?_) (fun u v hu hv => ?_)
        · rw [comp_mul hc]
          refine Subalgebra.sum_mem _ fun p _ => ?_
          by_cases hp : 0 < p
          · by_cases hp' : p ≤ m
            · exact Subalgebra.mul_mem _ (hlow p a hp hp') (hlow _ a' (by omega) (by omega))
            · rw [hvan _ a' ha' (by omega), mul_zero]
              exact zero_mem _
          · rw [hvan p a ha (by omega), zero_mul]
            exact zero_mem _
        · rw [map_add]
          exact add_mem hu hv
      let mm : Fin D := ⟨m, by omega⟩
      have hx' : x ∈ homog hc ((mm : ℕ) + 1 : ℤ) := by
        simpa only [mm, Nat.cast_add, Nat.cast_one] using hx
      let xv : homog hc ((mm : ℕ) + 1 : ℤ) := ⟨x, hx'⟩
      let t : homog hc ((mm : ℕ) + 1 : ℤ) :=
        ∑ j, (b mm).repr (Submodule.Quotient.mk xv) j • rep mm j
      have hzt : xv - t ∈ sqHomog hc ε ((mm : ℕ) + 1 : ℤ) := by
        rw [← Submodule.Quotient.eq]
        have h1 : Submodule.Quotient.mk (p := sqHomog hc ε ((mm : ℕ) + 1 : ℤ)) t =
            ∑ j, (b mm).repr (Submodule.Quotient.mk xv) j • b mm j := by
          change (sqHomog hc ε ((mm : ℕ) + 1 : ℤ)).mkQ t = _
          simp only [t, map_sum, map_smul, Submodule.mkQ_apply, hrep]
        rw [h1, (b mm).sum_repr]
      have ht : (t : A) ∈ S := by
        simp only [t, Submodule.coe_sum, Submodule.coe_smul]
        exact Subalgebra.sum_mem _ fun j _ =>
          Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (⟨mm, j⟩ : ι))) _
      have hz : ((xv - t : homog hc _) : A) ∈ S := by
        rw [← comp_self hc (xv - t).2]
        exact hsq _ hzt
      have hxt : x = ((xv - t : homog hc _) : A) + (t : A) := by
        rw [Submodule.coe_sub, sub_add_cancel]
      rw [hxt]
      exact add_mem hz ht
  -- Hence the homogeneous elements generate.
  have hgen : ∀ a ∈ s, a ∈ S := by
    intro a ha
    rw [← sum_comp hc a]
    refine Subalgebra.sum_mem _ fun p hp => ?_
    have hp0 : 0 ≤ p := by
      by_contra h
      exact (Finsupp.mem_support_iff.1 hp) (hneg a p (by omega))
    have hpD : p.toNat ≤ D :=
      le_trans (Finset.le_sup (f := Int.toNat) hp)
        (Finset.le_sup (f := fun a => (c a).coeff.support.sup Int.toNat) ha)
    refine hdeg p.toNat hpD _ ?_
    rw [Int.toNat_of_nonneg hp0]
    exact comp_mem_homog hc p a
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← hs, Algebra.adjoin_le_iff]
    exact hgen
  have hsurj : Function.Surjective (aeval yι : MvPolynomial ι R →ₐ[R] A) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
    exact hS
  -- The classes of the generators are linearly independent in `I / I²`.
  have hlin : ∀ a : ι → R, (∑ p, a p • yι p) ∈ RingHom.ker ε ^ 2 → ∀ p, a p = 0 := by
    intro a ha ⟨mm, j⟩
    have h1 := comp_mem_sq hc ε hε ((mm : ℕ) + 1 : ℤ) ha
    rw [map_sum] at h1
    have h2 : ∀ p : ι, comp hc ((mm : ℕ) + 1 : ℤ) (a p • yι p) =
        if p.1 = mm then a p • yι p else 0 := by
      intro p
      rw [map_smul, comp_of_mem hc (hy_mem p)]
      by_cases h : p.1 = mm
      · rw [ite_eq_left (by simp only [dι, h, Nat.cast_add, Nat.cast_one]), ite_eq_left h]
      · rw [ite_eq_right, ite_eq_right h, smul_zero]
        intro h'
        apply h
        apply Fin.ext
        simp only [dι, Nat.cast_add, Nat.cast_one] at h'
        omega
    simp_rw [h2] at h1
    rw [Fintype.sum_sigma, Finset.sum_eq_single mm (fun m _ hm => by simp [hm])
      (fun h => absurd (Finset.mem_univ mm) h)] at h1
    simp only [ite_true] at h1
    have h3 : ∑ j, a ⟨mm, j⟩ • b mm j = 0 := by
      have : ∑ j, a ⟨mm, j⟩ • b mm j =
          Submodule.Quotient.mk (p := sqHomog hc ε ((mm : ℕ) + 1 : ℤ))
            (∑ j, a ⟨mm, j⟩ • rep mm j) := by
        change _ = (sqHomog hc ε ((mm : ℕ) + 1 : ℤ)).mkQ _
        simp only [map_sum, map_smul, Submodule.mkQ_apply, hrep]
      rw [this, Submodule.Quotient.mk_eq_zero, mem_sqHomog]
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h1
    exact Fintype.linearIndependent_iff.1 (b mm).linearIndependent _ h3 j
  -- The kernel lies in the square of the ideal of variables.
  have hmap : ∀ q ∈ idealOfVars ι R ^ 2, aeval yι q ∈ RingHom.ker ε ^ 2 := by
    intro q hq
    have hle : (idealOfVars ι R).map (aeval yι) ≤ RingHom.ker ε := by
      rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      change aeval yι (X i) ∈ RingHom.ker ε
      rw [aeval_X]
      exact hy_ker i
    have h1 : (idealOfVars ι R ^ 2).map (aeval yι) ≤ RingHom.ker ε ^ 2 := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono hle 2
    exact h1 (Ideal.mem_map_of_mem _ hq)
  have hK : RingHom.ker (aeval yι : MvPolynomial ι R →ₐ[R] A) ≤ idealOfVars ι R ^ 2 := by
    intro f hf
    have hf0 : aeval yι f = 0 := RingHom.mem_ker.1 hf
    have hc0 : f.coeff 0 = 0 := by
      have h1 : ε (aeval yι f) = aeval (fun p => ε (yι p)) f := by
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      have h2 : (fun p => ε (yι p)) = 0 := funext fun p => RingHom.mem_ker.1 (hy_ker p)
      rw [hf0, map_zero, h2, MvPolynomial.aeval_zero, Algebra.algebraMap_self, RingHom.id_apply,
        MvPolynomial.constantCoeff_eq] at h1
      exact h1.symm
    set a : ι → R := fun i => f.coeff (Finsupp.single i 1)
    set g := f - ∑ i, C (a i) * X i with hg
    have hcoeffL : ∀ m, (∑ i, C (a i) * X i : MvPolynomial ι R).coeff m =
        ∑ i, if Finsupp.single i 1 = m then a i else 0 := by
      intro m
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, mul_ite, mul_one, mul_zero]
    have hg2 : g ∈ idealOfVars ι R ^ 2 := by
      refine mem_idealOfVars_sq_of_coeff g ?_ ?_
      · rw [hg, MvPolynomial.coeff_sub, hcoeffL, hc0]
        simp
      · intro i
        rw [hg, MvPolynomial.coeff_sub, hcoeffL, Finset.sum_eq_single i]
        · simp [a]
        · intro j _ hj
          rw [ite_eq_right]
          intro h
          exact hj (Finsupp.single_left_injective one_ne_zero h)
        · simp
    have hsumL : (∑ p, a p • yι p) ∈ RingHom.ker ε ^ 2 := by
      have hL : ∑ i, aeval yι (C (a i) * X i) = ∑ p, a p • yι p := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, aeval_C, aeval_X, Algebra.smul_def]
      have h1 : aeval yι f = ∑ p, a p • yι p + aeval yι g := by
        rw [hg, map_sub, map_sum, hL, add_sub_cancel]
      have h2 : (∑ p, a p • yι p) = -aeval yι g := by
        rw [hf0] at h1
        exact eq_neg_of_add_eq_zero_left h1.symm
      rw [h2]
      exact neg_mem (hmap g hg2)
    have ha0 := hlin a hsumL
    refine mem_idealOfVars_sq_of_coeff f hc0 fun i => ?_
    exact ha0 i
  have hinj : Function.Injective (aeval yι : MvPolynomial ι R →ₐ[R] A) :=
    aeval_injective_of_ker_le_sq hsurj hK
  -- Reindex by `Fin n`.
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, dι ∘ e.symm, yι ∘ e.symm, fun i => Nat.succ_pos _,
    fun i => hy_mem _, ?_⟩
  have hcomp : (aeval (yι ∘ e.symm) : MvPolynomial (Fin (Fintype.card ι)) R →ₐ[R] A) =
      (aeval yι).comp (rename e.symm) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp
  rw [hcomp, AlgHom.coe_comp]
  exact (Function.Bijective.comp ⟨hinj, hsurj⟩ (renameEquiv R e.symm).bijective)

end Cotangent

/-- **Positively graded formally smooth algebras over a local domain are polynomial.**
Let `R` be a Noetherian local domain and `A` a finitely generated, formally smooth
`R`-algebra with a `ℤ`-grading `c` that has no components of negative degree, together with
an augmentation `ε : A → R` whose value on `a` is the degree-zero component of `a`. Then `A`
is the polynomial algebra over `R` on finitely many homogeneous elements of positive
degree. -/
theorem exists_homogeneous_aeval_bijective_of_formallySmooth [IsDomain R] [IsNoetherianRing R]
    [IsLocalRing R] [Algebra.FiniteType R A] [Algebra.FormallySmooth R A]
    (hneg : ∀ a, ∀ n < 0, (c a).coeff n = 0) (ε : A →ₐ[R] R)
    (hε : ∀ a, (c a).coeff 0 = algebraMap R A (ε a)) :
    ∃ (n : ℕ) (d : Fin n → ℕ) (y : Fin n → A), (∀ i, 0 < d i) ∧ (∀ i, y i ∈ homog hc (d i)) ∧
      Function.Bijective (MvPolynomial.aeval y : MvPolynomial (Fin n) R →ₐ[R] A) := by
  let _ : Algebra A R := ε.toRingHom.toAlgebra
  have : IsScalarTower R A R := IsScalarTower.of_algebraMap_eq fun r => (ε.commutes r).symm
  exact exists_homogeneous_aeval_bijective_aux hc (fun a => hε a) hneg

end Langlands.CommutativeAlgebra.GradedLine
