import Langlands.Correspondence.Laumon.PolynomialZeroFamilyOver
import Langlands.Correspondence.Laumon.RelativeFibreIntegralConstancy
import Langlands.Correspondence.Laumon.RelativeSupportedSpecialization
import Langlands.Correspondence.Laumon.SectionCoincidenceClass
import WeilConjectures.TraceFormula.LocalTerm

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Polynomial
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k]

local notation "A" => affineSchemeOver k k[X]
local notation "P" F => affineSchemeOver k (AdjoinRoot F)

variable (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]

/-- The supported class of the origin as a section of the affine line over `k`. -/
def polynomialOriginClass :
    𝟙_ (Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) ⟶
      (boundedConstructibleUpperShriek ℓ (polynomialPoint (0 : k))).obj
        (dualizingComplex' ℓ A) :=
  sectionClass ℓ (toPoint A) (polynomialPoint 0) (toPoint_ext _ _)

/-- The Borel–Moore section on the zero scheme of a polynomial on the affine line. -/
def polynomialZeroSection (f : k[X]) : BorelMooreSection ℓ (P f) :=
  supportedBorelMooreSection ℓ (isPullback_polynomialZeroInclusionOver f).flip (polynomialOriginClass ℓ)
    (dualizingCurveToConstant ℓ A).hom (dualizingCurveToConstant ℓ A).inv

/-- The integral of the section on the zero scheme of a monic polynomial. -/
def polynomialZeroIntegral (f : k[X]) (hf : f.Monic) :
    End (𝟙_ (Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)) :=
  haveI := isProper_polynomialZeroOver_of_monic hf
  (polynomialZeroSection ℓ f).integral

section Family

variable {R : Type u} [CommRing R] [Algebra k R]

local notation "T" => affineSchemeOver k R

private theorem supportedBorelMooreSection_eq {F F' : A ⟶ A} (h : F = F')
    {Q : Over (Spec (.of k))} [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom]
    [IsSeparated Q.hom] {i : Q ⟶ A} {d : Q ⟶ point k} (hd : d = toPoint Q)
    (sq : IsPullback i d F (polynomialPoint 0)) (sq' : IsPullback i (toPoint Q) F' (polynomialPoint 0)) :
    supportedBorelMooreSection ℓ sq.flip (polynomialOriginClass ℓ)
        (dualizingCurveToConstant ℓ A).hom (dualizingCurveToConstant ℓ A).inv =
      supportedBorelMooreSection ℓ sq'.flip (polynomialOriginClass ℓ)
        (dualizingCurveToConstant ℓ A).hom (dualizingCurveToConstant ℓ A).inv := by
  subst F' d
  rfl

variable [Algebra.FiniteType k R]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D" V => Dᵇc(Over.left V)⟦Λ⟧

/-- The relative class on a polynomial zero scheme over an affine parameter scheme. -/
def polynomialFamilyRelativeClass (F : R[X]) :
    𝟙_ (D (P F)) ⟶ (boundedConstructibleUpperShriek ℓ (polynomialFamilyProjection F)).obj (𝟙_ (D T)) :=
  relativeSupportedClass ℓ (isPullback_polynomialZeroInclusionOver F).flip polynomialParameterProjection
    (polynomialOriginClass ℓ) (supportedFamilyComparison ℓ (F := polynomialMapOver F) isPullback_polynomialParameterProjection
      (dualizingCurveToConstant ℓ A).hom (dualizingCurveToConstant ℓ A).inv)

/-- The family class specializes to the zero-scheme class of the specialized polynomial. -/
theorem polynomialFamilyRelativeClass_specialize (a : R →ₐ[k] k) (F : R[X]) :
    relativeFibreSection ℓ (polynomialFamilyFibreSquare a F) (polynomialFamilyRelativeClass ℓ F) =
      polynomialZeroSection ℓ (F.map a.toRingHom) := by
  refine (relativeFibreSection_supportedFamily ℓ (isPullback_polynomialZeroInclusionOver F).flip
    isPullback_polynomialParameterProjection (isPullback_polynomialLineFibre a)
    (polynomialLineFibre_comp_projection a) (isPullback_polynomialZeroFibre a F)
    (polynomialFamilyFibreSquare a F) (polynomialOriginClass ℓ)
    (dualizingCurveToConstant ℓ A).hom (dualizingCurveToConstant ℓ A).inv).trans ?_
  exact supportedBorelMooreSection_eq ℓ (polynomialLineFibre_comp_polynomialMapOver a F)
    (toPoint_ext _ _)
    ((isPullback_polynomialZeroFibre a F).paste_horiz
      (isPullback_polynomialZeroInclusionOver F).flip).flip
    (isPullback_polynomialZeroInclusionOver _)

end Family

/-- The integrals of the zero-scheme classes of a monic polynomial family at any two
parameter values agree. -/
theorem polynomialZeroIntegral_specialize_eq (F : Polynomial (Polynomial k)) (hF : F.Monic)
    (a b : k) :
    polynomialZeroIntegral ℓ (F.map (Polynomial.evalRingHom a)) (hF.map _) =
      polynomialZeroIntegral ℓ (F.map (Polynomial.evalRingHom b)) (hF.map _) := by
  have hProper : IsProper (polynomialFamilyProjection (k := k) F).left := by
    rw [polynomialFamilyProjection_left]
    have : IsFinite (polynomialZeroProjection F) := isFinite_polynomialZeroProjection hF
    infer_instance
  have : PreconnectedSpace (affineSchemeOver k k[X]).left :=
    inferInstanceAs (PreconnectedSpace (Spec (.of k[X])))
  have hEval (c : k) : (Polynomial.aeval c).toRingHom = Polynomial.evalRingHom c :=
    Polynomial.ringHom_ext (fun _ ↦ by simp) (by simp)
  have : IsProper (P (F.map (Polynomial.aeval a).toRingHom)).hom :=
    isProper_polynomialZeroOver_of_monic (hF.map _)
  have : IsProper (P (F.map (Polynomial.aeval b).toRingHom)).hom :=
    isProper_polynomialZeroOver_of_monic (hF.map _)
  have h := relativeFibreSection_integral_eq ℓ
    (polynomialFamilyFibreSquare (Polynomial.aeval a) F)
    (polynomialFamilyFibreSquare (Polynomial.aeval b) F) (polynomialFamilyRelativeClass ℓ F)
  rw [polynomialFamilyRelativeClass_specialize, polynomialFamilyRelativeClass_specialize] at h
  rw [← hEval a, ← hEval b]
  exact h

section SplitFibre

variable {m : ℕ}

local notation "split" a => ∏ i, (X - C (a i))

private theorem polynomialZeroIntegral_congr {f g : k[X]} (h : f = g)
    (hf : f.Monic) (hg : g.Monic) :
    polynomialZeroIntegral ℓ f hf = polynomialZeroIntegral ℓ g hg := by
  subst g
  rfl

/-- The integral of the class of a reduced root of a monic linear polynomial is the
reduced-origin integral. -/
theorem polynomialZeroIntegral_X_sub_C (a : k) :
    polynomialZeroIntegral ℓ (X - C a) (monic_X_sub_C a) =
      polynomialZeroIntegral ℓ (X : k[X]) monic_X := by
  let roots : Fin 1 → k := fun _ ↦ a
  have hFam := polynomialZeroIntegral_specialize_eq ℓ (movingRootPolynomial roots)
    (movingRootPolynomial_monic roots) 1 0
  have hOne : (movingRootPolynomial roots).map (Polynomial.evalRingHom 1) = X - C a := by
    rw [movingRootPolynomial_map_one]
    simp [roots]
  have hZero : (movingRootPolynomial roots).map (Polynomial.evalRingHom 0) = X := by
    rw [movingRootPolynomial_map_zero, pow_one]
  exact (polynomialZeroIntegral_congr ℓ hOne.symm _ _).trans
    (hFam.trans (polynomialZeroIntegral_congr ℓ hZero _ _))

/-- The integral at the thick origin is the sum of the local terms at the distinct roots
of a split monic polynomial of the same degree. -/
theorem polynomialZeroIntegral_pow_eq_sum (a : Fin m → k) (ha : Function.Injective a) :
    polynomialZeroIntegral ℓ ((X : k[X]) ^ m) (monic_X.pow _) =
      ∑ i, (polynomialZeroSection ℓ (split a)).localTerm (splitRootComponentOver a ha i) := by
  have hMonic : (split a : k[X]).Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hFamily := polynomialZeroIntegral_specialize_eq ℓ (movingRootPolynomial a)
    (movingRootPolynomial_monic a) 0 1
  have hZero := polynomialZeroIntegral_congr ℓ (movingRootPolynomial_map_zero a).symm
    (monic_X.pow _) ((movingRootPolynomial_monic a).map _)
  have hOne := polynomialZeroIntegral_congr ℓ (movingRootPolynomial_map_one a)
    ((movingRootPolynomial_monic a).map _) hMonic
  have : IsProper (P (split a)).hom := isProper_polynomialZeroOver_of_monic hMonic
  exact (hZero.trans (hFamily.trans hOne)).trans
    (BorelMooreSection.integral_eq_sum_localTerm (fun _ : Fin m ↦ point k)
      (splitRootComponentOver a ha) (splitRootComponent_disjoint a ha)
      (splitRootComponent_cover a ha) (polynomialZeroSection ℓ (split a)))

end SplitFibre

end Langlands.Henniart.Laumon
