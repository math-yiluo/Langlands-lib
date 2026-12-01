import Langlands.Galois.HeckeCharacterCoefficientRealization
import Langlands.Galois.HeckeInduction.GoodPlace
import Langlands.Galois.CyclotomicTwist
import Langlands.Galois.QuadraticFrobeniusPatching.Arithmetic
import Langlands.Galois.HeckeInductionNormalization
import Langlands.Galois.FrobeniusLift
import Langlands.Global.HeckeCharacterUnramifiedNorm
import Langlands.ClassFieldTheory.Global.Artin.ArtinUniqueness

/-!
# Euler polynomials of induced and twisted coefficient realizations

For a continuous character `ρ` of `Gal(Ē/E)` with values in a topological field `C` that
realizes a Hecke character `χ` of `E` through `j : ℂ → C`, the representation of `Gal(K̄/K)`
induced from `ρ` has at almost every place `v` of `K` the Euler polynomial
`j(∏_{w | v} (1 - χ_w(ϖ_w) X ^ f(w|v)))`
(`IsCoefficientRealization.eventually_hasEulerPolynomialAt_inducedObject`). Twisting by a
character with value `c` on geometric Frobenius scales the variable by `c`
(`HasEulerPolynomialAt.twist_of_frobenius`).

Restriction to a finite extension raises the reciprocal roots of an Euler polynomial
`∏_{z ∈ m} (1 - z X)` to the residue degree
(`HasEulerPolynomialAt.pullbackAlongClosure_multisetEulerPolynomial`); this holds for the
restriction along any embedding of algebraic closures, since all such restrictions are
conjugate (`pullbackAlgebraMapEquiv`).

Finally, the induced Euler polynomial of `ξ · (χ ∘ N_{E'/E})` is that of `ξ` with the variable
scaled by `χ_v(ϖ_v)` (`inducedEulerPolynomial_mul_normComp`), and that of `ξ · ‖·‖^{b/2}` is
that of `ξ` with the variable scaled by `q_v^{-b/2}` (`inducedEulerPolynomial_mul_normPower`).
-/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.GaloisRepresentation

open Polynomial Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic.Unramified.WeakInduction
open scoped NumberField

section Scaling

variable {R : Type*} [CommRing R]

/-- Two successive scalings of the variable compose to the scaling by the product. -/
theorem comp_C_mul_X_comp_C_mul_X (P : R[X]) (a b : R) :
    (P.comp (C a * X)).comp (C b * X) = P.comp (C (a * b) * X) := by
  rw [comp_assoc]
  congr 1
  simp only [mul_comp, C_comp, X_comp, C_mul, mul_assoc]

/-- Scaling the variable by a unit is injective. -/
theorem comp_C_mul_X_injective {K : Type*} [Field K] {c : K} (hc : c ≠ 0) {P Q : K[X]}
    (h : P.comp (C c * X) = Q.comp (C c * X)) : P = Q := by
  have h' := congrArg (fun F : K[X] => F.comp (C c⁻¹ * X)) h
  simp only [comp_C_mul_X_comp_C_mul_X, mul_inv_cancel₀ hc, C_1, one_mul, comp_X] at h'
  exact h'

end Scaling

section MultisetEuler

/-- The Euler polynomial `∏_{z ∈ m} (1 - z X)` with reciprocal roots the multiset `m`. -/
def multisetEulerPolynomial {R : Type*} [CommRing R] (m : Multiset R) : R[X] :=
  (m.map fun z => 1 - C z * X).prod

theorem multisetEulerPolynomial_add {R : Type*} [CommRing R] (m m' : Multiset R) :
    multisetEulerPolynomial (m + m') = multisetEulerPolynomial m * multisetEulerPolynomial m' := by
  simp [multisetEulerPolynomial]

theorem multisetEulerPolynomial_nsmul {R : Type*} [CommRing R] (a : ℕ) (m : Multiset R) :
    multisetEulerPolynomial (a • m) = multisetEulerPolynomial m ^ a := by
  induction a with
  | zero => simp [multisetEulerPolynomial]
  | succ a ih => rw [succ_nsmul, multisetEulerPolynomial_add, ih, pow_succ]

theorem multisetEulerPolynomial_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (m : Multiset R) :
    (multisetEulerPolynomial m).map f = multisetEulerPolynomial (m.map f) := by
  simp [multisetEulerPolynomial, Polynomial.map_multiset_prod, Multiset.map_map]

theorem multisetEulerPolynomial_comp {R : Type*} [CommRing R] (m : Multiset R) (c : R) :
    (multisetEulerPolynomial m).comp (C c * X) =
      multisetEulerPolynomial (m.map fun z => z * c) := by
  rw [multisetEulerPolynomial, multisetEulerPolynomial, multiset_prod_comp, Multiset.map_map,
    Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp_apply, sub_comp, one_comp, mul_comp, C_comp, X_comp, C_mul]
  ring

/-- The Euler polynomial of a spectrum is the Euler polynomial of its multiset of values. -/
theorem eulerPolynomial_eq_multisetEulerPolynomial {n : ℕ} (s : Unramified.Eigenvalues n) :
    s.eulerPolynomial =
      multisetEulerPolynomial ((s : Multiset ℂˣ).map fun z : ℂˣ => (z : ℂ)) := by
  rw [Unramified.Eigenvalues.eulerPolynomial, multisetEulerPolynomial, Multiset.map_map]
  rfl

theorem reverse_X_sub_C_of_field {K : Type*} [Field K] (z : K) :
    (X - C z).reverse = 1 - C z * X := by
  simp [Polynomial.reverse]

theorem multisetEulerPolynomial_eq_reverse {K : Type*} [Field K] (m : Multiset K) :
    multisetEulerPolynomial m = ((m.map fun z => X - C z).prod).reverse := by
  induction m using Multiset.induction_on with
  | empty => simpa [multisetEulerPolynomial] using (reverse_C (1 : K)).symm
  | cons z m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, ← ih,
        reverse_X_sub_C_of_field]
      simp [multisetEulerPolynomial]

end MultisetEuler

section ChosenEmbedding

variable {K E : Type*} [Field K] [Field E]

/-- The ring homomorphism underlying Mathlib's chosen closure embedding for `f`. -/
def chosenClosureRingHom (f : K →+* E) : AlgebraicClosure K →+* AlgebraicClosure E := by
  letI : Algebra K E := f.toAlgebra
  exact (chosenClosureEmbedding f).toRingHom

theorem chosenClosureRingHom_commutes (f : K →+* E) (x : K) :
    chosenClosureRingHom f (algebraMap K (AlgebraicClosure K) x) =
      algebraMap E (AlgebraicClosure E) (f x) := by
  let : Algebra K E := f.toAlgebra
  exact QuadraticFrobeniusPatching.chosenClosureEmbedding_commutes f x

theorem chosenClosureRingHom_map (f : K →+* E) (g : Field.absoluteGaloisGroup E)
    (x : AlgebraicClosure K) :
    chosenClosureRingHom f (AlgEquiv.toRingEquiv (Field.absoluteGaloisGroup.map f g) x) =
      AlgEquiv.toRingEquiv g (chosenClosureRingHom f x) := by
  let : Algebra K E := f.toAlgebra
  exact QuadraticFrobeniusPatching.map_commutes f g x

end ChosenEmbedding

section Pullback

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {Λ : Type*} [Field Λ] [TopologicalSpace Λ]

/-- The chosen closure embedding of `algebraMap K E`, as an algebra map for the given algebra
structure. -/
def algebraMapClosureEmbedding : AlgebraicClosure K →ₐ[K] AlgebraicClosure E where
  toRingHom := chosenClosureRingHom (algebraMap K E)
  commutes' x :=
    (chosenClosureRingHom_commutes (algebraMap K E) x).trans
      (IsScalarTower.algebraMap_apply K E (AlgebraicClosure E) x).symm

theorem absoluteGaloisGroup_map_algebraMap_eq (a : Field.absoluteGaloisGroup E) :
    Field.absoluteGaloisGroup.map (algebraMap K E) a =
      restrictionAlongClosure (algebraMapClosureEmbedding (K := K) (E := E)) a := by
  apply AlgEquiv.ext
  intro x
  apply (algebraMapClosureEmbedding (K := K) (E := E)).injective
  have h1 := chosenClosureRingHom_map (algebraMap K E) a x
  have h2 := restrictionAlongClosure_commutes (algebraMapClosureEmbedding (K := K) (E := E)) a x
  exact h1.trans h2.symm

/-- Mathlib's pullback along `algebraMap K E` is isomorphic to the pullback along any embedding
of algebraic closures. -/
def pullbackAlgebraMapEquiv (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure E)
    (A : Objects K Λ) :
    FiniteRepresentation.Equiv (pullback (algebraMap K E) A).val
      (pullbackAlongClosure ι A).val := by
  let κ := algebraMapClosureEmbedding (K := K) (E := E)
  let e : FiniteRepresentation.Equiv (pullback (algebraMap K E) A).val
      (pullbackAlongClosure κ A).val :=
    Representation.Equiv.mk (LinearEquiv.refl Λ A.val) (fun a => by
      change 1 * A.val.representation (Field.absoluteGaloisGroup.map (algebraMap K E) a) =
        A.val.representation (restrictionAlongClosure κ a) * 1
      rw [one_mul, mul_one, absoluteGaloisGroup_map_algebraMap_eq])
  exact e.trans (pullbackAlongClosureEquiv ι κ A)

variable [NumberField K] [NumberField E]

/-- Restriction to `E` raises the reciprocal roots of the Euler polynomial at `v` to the residue
degree of `w | v`. -/
theorem HasEulerPolynomialAt.pullbackAlongClosure_multisetEulerPolynomial [IsAlgClosed Λ]
    (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure E) {A : Objects K Λ} {v : FinitePlace K}
    (w : FinitePlace E) [w.asIdeal.LiesOver v.asIdeal] {m : Multiset Λ}
    (hm : Multiset.card m = A.val.rank) (hA : HasEulerPolynomialAt A v (multisetEulerPolynomial m)) :
    HasEulerPolynomialAt (pullbackAlongClosure ι A) w
      (multisetEulerPolynomial (m.map fun z => z ^ w.asIdeal.inertiaDeg (𝓞 K))) := by
  set Q : Λ[X] := (m.map fun z => X - C z).prod with hQdef
  have hQ : Q.natDegree = A.val.rank := (natDegree_multiset_prod_X_sub_C_eq_card m).trans hm
  rw [multisetEulerPolynomial_eq_reverse] at hA
  have h := QuadraticFrobeniusPatching.hasEulerPolynomialAt_pullback_pow v w hQ hA
  have hroots : frobeniusRootPower (w.asIdeal.inertiaDeg (𝓞 K)) Q =
      ((m.map fun z => z ^ w.asIdeal.inertiaDeg (𝓞 K)).map fun z => X - C z).prod := by
    rw [frobeniusRootPower, hQdef, roots_multiset_prod_X_sub_C, Multiset.map_map]
    rfl
  rw [hroots, ← multisetEulerPolynomial_eq_reverse] at h
  exact (QuadraticFrobeniusPatching.hasEulerPolynomialAt_equiv
    (pullbackAlgebraMapEquiv ι A) w _).mp h

end Pullback

section Twist

variable {K : Type*} [Field K] [NumberField K] {Λ : Type*} [Field Λ] [TopologicalSpace Λ]
  [IsTopologicalRing Λ]

/-- Twisting by a character trivial on inertia at `v` with value `c` on every geometric
Frobenius lift scales the variable of the Euler polynomial by `c`. -/
theorem HasEulerPolynomialAt.twist_of_frobenius {A : Objects K Λ} {v : FinitePlace K} {P : Λ[X]}
    (hA : HasEulerPolynomialAt A v P) (χ : Field.absoluteGaloisGroup K →* Λˣ)
    (hχ : Continuous fun g => (χ g : Λ)) {c : Λ}
    (hI : ∀ i : localInertia v,
      χ (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding v) i.val) = 1)
    (hF : ∀ g : LocalGroup v, IsGeometricFrobeniusLift v g →
      (χ (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding v) g) : Λ) = c) :
    HasEulerPolynomialAt (twist χ hχ A) v (P.comp (C c * X)) := by
  obtain ⟨hIA, g, hg, hP⟩ := hA
  refine ⟨isUnramifiedAt_twist _ _ _ hIA hI, g, hg, ?_⟩
  rw [atFinitePlace, eulerPolynomial_pullback, eulerPolynomial_twist, hF g hg]
  change (eulerPolynomial (atFinitePlace v A) g).comp _ = _
  rw [hP]

end Twist

section Induction

variable {K E : Type*} [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]
  {Λ : Type*} [Field Λ] [TopologicalSpace Λ] [IsTopologicalRing Λ]

/-- **Euler polynomials of an induced coefficient realization.** If `ρ` realizes `χ` through
`j`, then at almost every place `v` of `K`, `E/K` and `χ` are unramified above `v` and the
representation induced from `ρ` has Euler polynomial the image under `j` of the induced Euler
polynomial of `χ`, for every family of uniformizers above `v`. -/
theorem IsCoefficientRealization.eventually_hasEulerPolynomialAt_inducedObject
    (e : AlgebraicClosure K →ₐ[K] AlgebraicClosure E) {j : ℂ →+* Λ} {χ : HeckeCharacter E}
    {ρ : Field.absoluteGaloisGroup E →ₜ* Λˣ} (h : IsCoefficientRealization j χ ρ) :
    ∀ᶠ v : FinitePlace K in Filter.cofinite, IsUnramifiedAbove χ v ∧
      ∀ ϖ : ∀ w : FinitePlacesAbove E v, (FiniteCompletion E w.1)ˣ, IsUniformizerFamily v ϖ →
        HasEulerPolynomialAt (HeckeInduction.inducedObject e ρ) v
          ((inducedEulerPolynomial χ v ϖ).map j) := by
  classical
  let SE : Finset (FinitePlace E) := (Filter.eventually_cofinite.mp h).toFinset
  have hSE : ∀ w ∉ SE, χ.IsUnramifiedAt w ∧
      (∀ i : localInertia w,
        ρ (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding w) i.val) = 1) ∧
      ∀ ϖ : (FiniteCompletion E w)ˣ,
        Valued.v (ϖ : FiniteCompletion E w) = WithZero.exp (-1 : ℤ) →
        ∀ g : LocalGroup w, IsGeometricFrobeniusLift w g →
          (ρ (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding w) g) : Λ) =
            j (χ.finiteComponent w ϖ) := by
    intro w hw
    have hw' : ¬ ¬ _ := fun hn => hw ((Set.Finite.mem_toFinset _).mpr hn)
    exact not_not.mp hw'
  let M := HeckeInduction.normalClosureField (K := K) (E := E)
  let : NumberField M := NumberField.of_module_finite K M
  let S : Finset (FinitePlace K) :=
    SE.image (fun w => w.under (𝓞 K)) ∪
      (ClassFieldTheory.Global.Artin.finite_setOf_ramified K E).toFinset ∪
      (ClassFieldTheory.Global.Artin.finite_setOf_ramified K M).toFinset
  rw [Filter.eventually_cofinite]
  refine S.finite_toSet.subset fun v hv => ?_
  by_contra hvS
  apply hv
  have hSEv : ∀ w : FinitePlacesAbove E v, w.1 ∉ SE := fun w hw =>
    hvS (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨w.1, hw, finitePlacesAbove_under v w⟩)))
  have hram : ∀ w : FinitePlacesAbove E v, w.1.asIdeal.ramificationIdx (𝓞 K) = 1 := by
    intro w
    have hu : Algebra.IsUnramifiedAt (𝓞 K) w.1.asIdeal := by
      by_contra hn
      exact hvS (Finset.mem_union_left _ (Finset.mem_union_right _
        ((Set.Finite.mem_toFinset _).mpr ⟨w.1, w.2, hn⟩)))
    exact Ideal.ramificationIdx_eq_one w.1.asIdeal (𝓞 K)
  have hM : Algebra.IsUnramifiedAt (𝓞 K)
      (HeckeInduction.inducedPlace v M).asIdeal := by
    by_contra hn
    exact hvS (Finset.mem_union_right _
      ((Set.Finite.mem_toFinset _).mpr
        ⟨HeckeInduction.inducedPlace v M, HeckeInduction.inducedPlace_liesOver v M, hn⟩))
  refine ⟨fun w => ⟨hram w, (hSE w.1 (hSEv w)).1⟩, fun ϖ hϖ => ?_⟩
  have hP : (inducedEulerPolynomial χ v ϖ).map j =
      ∏ w : FinitePlacesAbove E v, (1 - C (j (χ.finiteComponent w.1 (ϖ w))) *
        X ^ w.1.asIdeal.inertiaDeg (𝓞 K)) := by
    simp only [inducedEulerPolynomial, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X]
  rw [hP]
  apply HeckeInduction.hasEulerPolynomialAt_inducedObject e ρ v hram hM
  · intro w x hx
    exact (hSE w.1 (hSEv w)).2.1 ⟨x, hx⟩
  · intro w x hx
    exact (hSE w.1 (hSEv w)).2.2 (ϖ w) (hϖ w) x hx

end Induction

section InducedEuler

variable {E E' : Type*} [Field E] [NumberField E] [Field E'] [NumberField E'] [Algebra E E']

/-- The induced Euler polynomial of `ξ · ‖·‖^{b/2}` is that of `ξ` with the variable scaled by
`q_v ^ (-b/2)`. -/
theorem inducedEulerPolynomial_mul_normPower (ξ : HeckeCharacter E') (b : ℕ) (v : FinitePlace E)
    (ϖ : ∀ w : FinitePlacesAbove E' v, (FiniteCompletion E' w.1)ˣ)
    (hϖ : IsUniformizerFamily v ϖ) :
    inducedEulerPolynomial (ξ * HeckeCharacter.normPower E' ((b : ℂ) / 2)) v ϖ =
      (inducedEulerPolynomial ξ v ϖ).comp
        (C ((Cohomology.Weights.radius (residueCardinality v) (-(b : ℤ)) : ℝ) : ℂ) * X) := by
  rw [inducedEulerPolynomial, inducedEulerPolynomial, prod_comp]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hmul : (((ξ * HeckeCharacter.normPower E' ((b : ℂ) / 2)).finiteComponent w.1 (ϖ w) :
      ℂˣ) : ℂ) = (ξ.finiteComponent w.1 (ϖ w) : ℂ) *
        ((HeckeCharacter.normPower E' ((b : ℂ) / 2)).finiteComponent w.1 (ϖ w) : ℂ) := rfl
  rw [hmul, normPower_uniformizer b v w (ϖ w) (hϖ w)]
  simp only [sub_comp, one_comp, mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, C_mul]
  ring

end InducedEuler

section InducedNormComp

variable {E E' : Type u} [Field E] [NumberField E] [Field E'] [NumberField E'] [Algebra E E']

/-- The induced Euler polynomial of `ξ · (χ ∘ N_{E'/E})` at a place above which `E'/E` is
unramified and where `χ` is unramified is that of `ξ` with the variable scaled by `χ_v(ϖ_v)`. -/
theorem inducedEulerPolynomial_mul_normComp (ξ : HeckeCharacter E') (χ : HeckeCharacter E)
    (v : FinitePlace E) (hram : ∀ w : FinitePlacesAbove E' v, w.1.asIdeal.ramificationIdx (𝓞 E) = 1)
    (hχ : χ.IsUnramifiedAt v) (ϖ : ∀ w : FinitePlacesAbove E' v, (FiniteCompletion E' w.1)ˣ)
    (hϖ : IsUniformizerFamily v ϖ) (ϖv : (FiniteCompletion E v)ˣ)
    (hϖv : Valued.v (ϖv : FiniteCompletion E v) = WithZero.exp (-1 : ℤ)) :
    inducedEulerPolynomial (ξ * HeckeCharacter.normComp (L := E') χ) v ϖ =
      (inducedEulerPolynomial ξ v ϖ).comp (C ((χ.finiteComponent v ϖv : ℂˣ) : ℂ) * X) := by
  rw [inducedEulerPolynomial, inducedEulerPolynomial, prod_comp]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hmul : (((ξ * HeckeCharacter.normComp (L := E') χ).finiteComponent w.1 (ϖ w) :
      ℂˣ) : ℂ) = (ξ.finiteComponent w.1 (ϖ w) : ℂ) *
        ((HeckeCharacter.normComp (L := E') χ).finiteComponent w.1 (ϖ w) : ℂ) := rfl
  rw [hmul, HeckeCharacter.normComp_finiteComponent_uniformizer χ v w (hram w) hχ (ϖ w) (hϖ w)
    ϖv hϖv]
  simp only [sub_comp, one_comp, mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, C_mul,
    Units.val_pow_eq_pow_val]
  ring

end InducedNormComp

end Langlands.GaloisRepresentation
