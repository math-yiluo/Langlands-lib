import Langlands.AbelianScheme.ComplexAppellHumbertPositiveMultipleStatement
import Langlands.AbelianScheme.ComplexAmpleWeilFormReduction
import Langlands.AbelianScheme.ComplexRiemannFormRealizationStatement
import Langlands.AbelianScheme.Tate.WeilFiniteGeometricNondegeneracyProof
import Langlands.AbelianScheme.Tate.PrimitiveHom
import Langlands.AbelianScheme.TorsionFiniteEtale
import Langlands.AlgebraicGeometry.Picard.FiniteWeilTransitionProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.AlgebraicallyClosedFieldPolarizationDivisionProof
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Positive Riemann forms are Weil forms of ample line bundles

`ComplexRiemannFormRealizationStatement` follows from the Weil formula for
Appell–Humbert data, `ComplexAppellHumbertWeilStatement`, and from
`ComplexAppellHumbertPositiveMultipleStatement`, which realizes a positive multiple
`N E` of a positive Appell–Humbert form by an ample line bundle `M`. The Weil formula
shows that the Mumford map `φ_M` kills the `N`-torsion, so `φ_M = N μ`; the division
theorem for polarizations over an algebraically closed field makes `μ` the Mumford
map of an ample line bundle, and the compatibility of the finite Weil pairings with
the divisibility transitions computes the Weil values of `μ` from those of `φ_M`. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard PolarizedFiniteLevel

/-! ### The negative of a Riemann form -/

namespace ComplexRiemannForm

variable {d : ℕ} {Λ : Submodule ℤ (Fin d → ℂ)}

/-- The negative `E = -R` of a Riemann form `R`, as an integral alternating form. -/
def negAlternatingForm (R : ComplexRiemannForm Λ) : ComplexIntegralAlternatingForm Λ where
  integralForm := -R.integralForm
  realForm := -R.realForm
  integral_agreement v w := by
    simp [R.integral_agreement v w]
  alternating := R.alternating.neg
  complex_invariant x y := by
    simp [R.complex_invariant x y]

@[simp]
theorem negAlternatingForm_integralForm (R : ComplexRiemannForm Λ) :
    R.negAlternatingForm.integralForm = -R.integralForm :=
  rfl

/-- The Hermitian form of `-R` is positive definite: `(-R)(i x, x) = R(x, i x) > 0`. -/
theorem negAlternatingForm_positive (R : ComplexRiemannForm Λ) (x : Fin d → ℂ) (hx : x ≠ 0) :
    0 < R.negAlternatingForm.realForm (Complex.I • x) x := by
  change 0 < -R.realForm (Complex.I • x) x
  rw [R.alternating.neg_eq (Complex.I • x) x]
  exact R.positive x hx

end ComplexRiemannForm

/-! ### Complex values of roots of unity -/

/-- The complex number underlying a root of unity in the global sections of `Spec ℂ`. -/
def complexRootValue {n : ℕ} (ζ : TateTwist.Level Γ(complexTest.left, ⊤) n) : ℂ :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (Additive.toMul ζ).val.val

theorem complexRootValue_injective (n : ℕ) :
    Function.Injective (complexRootValue (n := n)) := by
  intro a b h
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  exact (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.injective h

theorem complexRootValue_zero (n : ℕ) :
    complexRootValue (0 : TateTwist.Level Γ(complexTest.left, ⊤) n) = 1 :=
  map_one (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom

theorem complexRootValue_nsmul {n : ℕ} (k : ℕ) (ζ : TateTwist.Level Γ(complexTest.left, ⊤) n) :
    complexRootValue (k • ζ) = complexRootValue ζ ^ k := by
  unfold complexRootValue
  rw [← map_pow]
  rfl

theorem complexRootValue_transition {n m : ℕ} (h : n ∣ m)
    (ζ : TateTwist.Level Γ(complexTest.left, ⊤) m) :
    complexRootValue (TateTwist.transition Γ(complexTest.left, ⊤) h ζ) =
      complexRootValue ζ ^ (m / n) := by
  unfold complexRootValue
  rw [← map_pow]
  rfl

/-- Nonzero natural numbers are units in the global sections of `Spec ℂ`. -/
theorem complexBase_isUnit_natCast (k : GroupScheme.Tate.Index (fun _ => True)) :
    IsUnit (k.val : Γ(ComplexBase, ⊤)) := by
  have hk : ((k.val : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr k.property.1.ne'
  have h := hk.isUnit.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  rwa [map_natCast] at h

/-- `exp(2 π i ε / (n N)) ^ N = exp(2 π i ε / n)`. -/
theorem complex_exp_two_pi_I_div_mul_pow (ε : ℤ) {n N : ℕ} (hN : 0 < N) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ε : ℂ) / ((n * N : ℕ) : ℂ)) ^ N =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ε : ℂ) / (n : ℂ)) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  push_cast
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp

/-! ### Division of a Mumford map by the Weil formula -/

section Division

variable (P : Prerequisites.{0}) {A : AbelianScheme ComplexBase} (u : ComplexExponential A)
  (W : DualWitness A)

local notation "levelPair" => finiteWeilLevelBilinearMap P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual
  W.inverseBundle W.evaluation

theorem complexPolarizationWeilValue_eq_complexRootValue (lam : A ⟶ W.dual P) (n : ℕ)
    (hn : 0 < n) (x y : u.periodLattice) :
    complexPolarizationWeilValue P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability A u W.hasDual W.geometry
        W.inverseBundle W.evaluation lam n hn x y =
      complexRootValue (levelPair n complexTest (u.periodTorsionMap n hn x)
        (GroupScheme.Tate.levelMap complexTest (groupHom lam) n (u.periodTorsionMap n hn y))) :=
  rfl

/-- If the Weil values of `lam` are computed by `N E`, then `lam` kills the `N`-torsion. -/
theorem levelMap_eq_zero_of_isComplexWeilForm_nsmul {σ : ℤ} {lam : A ⟶ W.dual P}
    {E : LinearMap.BilinForm ℤ u.periodLattice} {N : ℕ} (hN : 0 < N)
    (h : IsComplexWeilForm P u W σ lam (N • E))
    (z : GroupScheme.Tate.Level A.toGrp complexTest N) :
    GroupScheme.Tate.levelMap complexTest (groupHom lam) N z = 0 := by
  obtain ⟨y, rfl⟩ := u.periodTorsionMap_surjective N hN z
  have hzero : ∀ w, levelPair N complexTest w
      (GroupScheme.Tate.levelMap complexTest (groupHom lam) N (u.periodTorsionMap N hN y)) =
        0 := by
    intro w
    obtain ⟨x, rfl⟩ := u.periodTorsionMap_surjective N hN w
    apply complexRootValue_injective
    rw [complexRootValue_zero, ← complexPolarizationWeilValue_eq_complexRootValue,
      h N hN x y, LinearMap.smul_apply, LinearMap.smul_apply, nsmul_eq_mul, zpow_mul,
      zpow_natCast]
    have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (σ : ℂ) / (N : ℂ)) ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have he : (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (σ : ℂ) / (N : ℂ)) =
          (σ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        field_simp
      rw [he]
      exact Complex.exp_int_mul_two_pi_mul_I σ
    rw [h1, one_zpow]
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  exact (geometricFiniteWeilNondegeneracy.{0} P.preservation P.square P.universality
    P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
    relativeFiniteWeilTransition ComplexBase A W.hasDual W.geometry W.inverseBundle
    W.evaluation ℂ (𝟙 ComplexBase) N hNC).2 _ hzero

/-- If the Weil values of `lam` are computed by `N E`, then `lam` is `N` times a
homomorphism. -/
theorem exists_nsmul_eq_of_isComplexWeilForm_nsmul {σ : ℤ} {lam : A ⟶ W.dual P}
    {E : LinearMap.BilinForm ℤ u.periodLattice} {N : ℕ} (hN : 0 < N)
    (h : IsComplexWeilForm P u W σ lam (N • E)) :
    ∃ mu : A ⟶ W.dual P, N • mu = lam :=
  (Tate.exists_nsmul_eq_iff_levelMap_eq_zero torsionFiniteEtale complexBase_isUnit_natCast
    (𝟙 ComplexBase) lam hN).mpr (levelMap_eq_zero_of_isComplexWeilForm_nsmul P u W hN h)

/-- If the Weil values of `N mu` are computed by `N E`, then those of `mu` are computed
by `E`: the Weil pairing at level `n` of `mu` is the `N`-th power of the pairing at
level `n N`. -/
theorem isComplexWeilForm_of_nsmul {σ : ℤ} {mu : A ⟶ W.dual P}
    {E : LinearMap.BilinForm ℤ u.periodLattice} {N : ℕ} (hN : 0 < N)
    (h : IsComplexWeilForm P u W σ (N • mu) (N • E)) :
    IsComplexWeilForm P u W σ mu E := by
  intro n hn x y
  have hm : 0 < n * N := Nat.mul_pos hn hN
  have hdvd : n ∣ n * N := dvd_mul_right n N
  have hx := u.transition_periodTorsionMap hn hm hdvd x
  have hy := u.transition_periodTorsionMap hn hm hdvd y
  have hpair := finiteWeilLevelBilinearMap_transition P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual
    W.inverseBundle W.evaluation relativeFiniteWeilTransition.{0} complexTest hn hm hdvd
    (u.periodTorsionMap (n * N) hm x)
    (GroupScheme.Tate.levelMap complexTest (groupHom mu) (n * N)
      (u.periodTorsionMap (n * N) hm y))
  rw [complexPolarizationWeilValue_eq_complexRootValue, ← hx, ← hy,
    GroupScheme.Tate.levelMap_transition]
  erw [← hpair]
  rw [complexRootValue_transition, Nat.mul_div_cancel_left N hn, ← complexRootValue_nsmul,
    ← map_nsmul]
  erw [← Tate.levelMap_nsmul]
  rw [← complexPolarizationWeilValue_eq_complexRootValue, h (n * N) hm x y,
    LinearMap.smul_apply, LinearMap.smul_apply, nsmul_eq_mul, zpow_mul,
    zpow_natCast, complex_exp_two_pi_I_div_mul_pow σ hN]

end Division

/-! ### Mumford maps of ample bundles over `ℂ` -/

section Ample

variable (P : Prerequisites.{0}) {A : AbelianScheme ComplexBase} (W : DualWitness A)

/-- A homomorphism with a positive multiple equal to the Mumford map of an ample line
bundle is itself the Mumford map of an ample line bundle. -/
theorem exists_isAmple_lineBundleMumford_eq_of_nsmul (mu : A ⟶ W.dual P) {N : ℕ}
    (hN : 0 < N) (M : LineBundle A.X.left) (hM : M.IsAmple)
    (h : N • mu = lineBundleMumford P A W M) :
    ∃ L : LineBundle A.X.left, L.IsAmple ∧ lineBundleMumford P A W L = mu := by
  have hpres : HasAmpleMumfordPresentation P.preservation P.square A W.hasDual
      (groupHom (N • mu)).hom.hom := by
    rw [h]
    exact hasAmpleMumfordPresentation_lineBundleMumford P A W M hM
  obtain ⟨L, B, evB, M', ev', hL, hmapL⟩ :=
    algebraicallyClosedFieldPolarizationDivision P ℂ A W mu N hN hpres
  refine ⟨L, hL, (W.parameterMap_injective P ?_).symm⟩
  exact hmapL.trans (lineBundleMumford_parameterMap_eq P A W L B evB M' ev').symm

end Ample

/-! ### The realization -/

/-- The Weil formula for Appell–Humbert data and the realization of positive multiples
of positive Appell–Humbert forms by ample line bundles give the realization of every
positive Riemann form, with the sign `-σ` for the sign `σ` of the Weil formula. -/
theorem complexRiemannFormRealization_of_appellHumbert
    (hWeil : ComplexAppellHumbertWeilStatement)
    (hMultiple : ComplexAppellHumbertPositiveMultipleStatement) :
    ComplexRiemannFormRealizationStatement := by
  obtain ⟨σ, hσ, hW⟩ := hWeil
  intro P A u W R
  obtain ⟨N, hN, M, hM, F', α, c, hc, hF'⟩ :=
    hMultiple A u R.negAlternatingForm R.negAlternatingForm_positive
  have hφ : IsComplexWeilForm P u W σ (lineBundleMumford P A W M)
      (N • R.negAlternatingForm.integralForm) := by
    rw [← hF']
    exact hW P A u W M hM F' α c hc
  obtain ⟨mu, hmu⟩ := exists_nsmul_eq_of_isComplexWeilForm_nsmul P u W hN hφ
  rw [← hmu] at hφ
  have hmuW := isComplexWeilForm_neg P u W σ mu _ (isComplexWeilForm_of_nsmul P u W hN hφ)
  rw [ComplexRiemannForm.negAlternatingForm_integralForm, neg_neg] at hmuW
  obtain ⟨L, hL, hLmu⟩ := exists_isAmple_lineBundleMumford_eq_of_nsmul P W mu hN M hM hmu
  refine ⟨L, hL, ?_⟩
  rw [hLmu]
  rcases hσ with rfl | rfl
  · exact Or.inr hmuW
  · rw [neg_neg] at hmuW
    exact Or.inl hmuW

end Langlands.AbelianScheme
