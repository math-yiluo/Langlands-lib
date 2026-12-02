import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Torus.Maximal
import Langlands.Shimura.Unitary.HarrisLevelFreeSmall
import Langlands.Shimura.Unitary.KottwitzFrobeniusPlaces
import Langlands.Shimura.Unitary.RationalGroupScheme
import Langlands.TraceFormula.TwistedOrbital

/-! # Elliptic triples for the Harris CM point count

The three entries and their conjugacies are those in Kottwitz (1990), §§2–3.
The local matching conditions are (a) and (b) of Kottwitz (1992), p. 662.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σ" => D.toSecondKindInvolution.rationalInvolution
local notation "Gℝ" => baseChanged ℚ ℝ D.rationalGroupScheme

/-- Ellipticity of a rational element means that its real point lies in a maximal
real torus whose real split subtori are central in the real group. -/
def IsElliptic (gamma₀ : (σ).similitudes) : Prop :=
  ∃ (T : CommGroupScheme (Spec (CommRingCat.of ℝ))) (i : T.toGrp ⟶ Gℝ),
    IsMaximalTorus i ∧
    (∀ (S : CommGroupScheme (Spec (CommRingCat.of ℝ))) (j : S.toGrp ⟶ T.toGrp),
      IsSplitSubtorus j → IsCentral (j ≫ i)) ∧
    ∃ t : rationalPoints T.toGrp,
      (D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℝ))
        (baseChangeCoeffEquiv ℚ ℝ D.rationalGroupScheme (rationalPoints.map i t)) =
          (σ).diagonalPoints ℝ gamma₀

/-- The rational, prime-to-`p` adelic and extension-field entries of a triple.
The field `M` is the unramified extension used for the Frobenius power when
applying the point-counting formula. -/
structure KottwitzTriple (p : ℕ) (M : Type u) [Field M] [Algebra ℚ M] where
  rational : (σ).similitudes
  away : (σ).PrimeToPoints p
  delta : (σ).Points M

namespace KottwitzTriple

variable {D} {p : ℕ} {M : Type u} [Field M] [Algebra ℚ M]

/-- Condition (a) of (5.1). At each finite place away from `p`, the adelic entry
is conjugate to the rational entry over the algebraic closure of the completion. -/
def HasMatchingAwayComponents (t : KottwitzTriple D p M) : Prop :=
  ∀ v : PrimeToFinitePlace p,
    IsConj ((σ).diagonalPoints (AlgebraicClosure (FiniteCompletion ℚ v.1)) t.rational)
      ((σ).pointsMap (IsScalarTower.toAlgHom ℚ (FiniteCompletion ℚ v.1) _)
        (DefiniteForms.primeToLocalMap σ p v t.away))

/-- The ordered cyclic product of `δ, τ(δ), …, τ^(r-1)(δ)` in the extension-field
point group. Here `τ` acts on the coefficients. -/
def norm (τ : M ≃ₐ[ℚ] M) (r : ℕ) (t : KottwitzTriple D p M) : (σ).Points M :=
  ((List.range r).map fun i => (σ).pointsEquiv (τ ^ i) t.delta).prod

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
theorem norm_succ (τ : M ≃ₐ[ℚ] M) (r : ℕ) (t : KottwitzTriple D p M) :
    t.norm τ (r + 1) = t.norm τ r * (σ).pointsEquiv (τ ^ r) t.delta := by
  simp [norm, List.range_succ]

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
/-- In a full Frobenius period, twisted conjugation of the local entry conjugates
its ordered norm by the same element. -/
theorem norm_twistedConj (τ : M ≃ₐ[ℚ] M) {r : ℕ} (hτ : τ ^ r = 1)
    (t : KottwitzTriple D p M) (x : (σ).Points M) :
    ({t with delta := twistedConj ((σ).pointsMap τ.toAlgHom) x t.delta} :
      KottwitzTriple D p M).norm τ r = x⁻¹ * t.norm τ r * x := by
  have hmul (a b : M ≃ₐ[ℚ] M) (y : (σ).Points M) :
      (σ).pointsEquiv a ((σ).pointsEquiv b y) = (σ).pointsEquiv (a * b) y :=
    (σ).pointsMap_apply_apply b.toAlgHom a.toAlgHom y
  have hone (y : (σ).Points M) : (σ).pointsEquiv (1 : M ≃ₐ[ℚ] M) y = y := by
    change (σ).pointsMap (AlgHom.id ℚ M) y = y
    rw [AlgebraInvolution.pointsMap_id]
    rfl
  let t' : KottwitzTriple D p M := {t with delta := x⁻¹ * t.delta * (σ).pointsEquiv τ x}
  have hnorm (k : ℕ) : t'.norm τ k = x⁻¹ * t.norm τ k * (σ).pointsEquiv (τ ^ k) x := by
    induction k with
    | zero => simp only [norm, List.range_zero, List.map_nil, List.prod_nil, pow_zero,
        hone, mul_one, inv_mul_cancel]
    | succ k ih =>
      rw [norm_succ, norm_succ, ih]
      simp only [t', map_mul, map_inv, hmul, ← pow_succ]
      group
  change t'.norm τ r = _
  rw [hnorm, hτ, hone]

variable [Fact p.Prime]

/-- Condition (b) of (5.1). The ordered norm and the rational entry are conjugate
in the group over the algebraic closure of `ℚ_p`. -/
def HasMatchingNorm (τ : M ≃ₐ[ℚ] M) (r : ℕ)
    (e : M →ₐ[ℚ] PadicAlgCl p) (t : KottwitzTriple D p M) : Prop :=
  IsConj ((σ).diagonalPoints (PadicAlgCl p) t.rational)
    ((σ).pointsMap e (t.norm τ r))

/-- The real ellipticity and geometric matching conditions of the triple sum
in (5.1) after omitting condition (c), as permitted by the support of `φ_j`. -/
def IsEllipticTriple (τ : M ≃ₐ[ℚ] M) (r : ℕ)
    (e : M →ₐ[ℚ] PadicAlgCl p) (t : KottwitzTriple D p M) : Prop :=
  IsElliptic D t.rational ∧ t.HasMatchingAwayComponents ∧ t.HasMatchingNorm τ r e

omit [Fact p.Prime] in
/-- Stable conjugacy of rational entries, ordinary conjugacy of away entries
and arithmetic Frobenius twisted conjugacy of the extension-field entries. -/
def Equivalent (τ : M ≃ₐ[ℚ] M) (t t' : KottwitzTriple D p M) : Prop :=
  IsConj ((σ).diagonalPoints (AlgebraicClosure ℚ) t.rational)
    ((σ).diagonalPoints (AlgebraicClosure ℚ) t'.rational) ∧
  IsConj t.away t'.away ∧
  IsTwistedConjugate ⊤ ((σ).pointsMap τ.toAlgHom) t.delta t'.delta

omit [Fact p.Prime] in
/-- The three conjugacies give an equivalence relation on representatives. -/
def equivalenceSetoid (τ : M ≃ₐ[ℚ] M) : Setoid (KottwitzTriple D p M) where
  r := Equivalent τ
  iseqv := by
    let f := (σ).pointsMap τ.toAlgHom
    refine ⟨?_, ?_, ?_⟩
    · intro t
      exact ⟨IsConj.refl _, IsConj.refl _, 1, Subgroup.mem_top _, by simp⟩
    · rintro t t' ⟨h₀, ha, x, -, hx⟩
      have hx' : twistedConj f x t.delta = t'.delta := hx
      refine ⟨h₀.symm, ha.symm, x⁻¹, Subgroup.mem_top _, ?_⟩
      change twistedConj f x⁻¹ t'.delta = t.delta
      rw [← hx', twistedConj_mul, mul_inv_cancel, twistedConj_one]
    · rintro t₁ t₂ t₃ ⟨h₀, ha, x, -, hx⟩ ⟨h₀', ha', y, -, hy⟩
      have hx' : twistedConj f x t₁.delta = t₂.delta := hx
      have hy' : twistedConj f y t₂.delta = t₃.delta := hy
      refine ⟨h₀.trans h₀', ha.trans ha', x * y, Subgroup.mem_top _, ?_⟩
      change twistedConj f (x * y) t₁.delta = t₃.delta
      rw [← twistedConj_mul, hx', hy']

/-- The index of elliptic triples given by the three conjugacy relations. The
rational entries index stable classes, and within each fixed rational class the
other two entries index the separate conjugacy and twisted conjugacy classes. -/
def EllipticClasses (τ : M ≃ₐ[ℚ] M) (r : ℕ) (e : M →ₐ[ℚ] PadicAlgCl p) :=
  Quotient ((equivalenceSetoid (D := D) (p := p) τ).comap
    (Subtype.val : {t : KottwitzTriple D p M // t.IsEllipticTriple τ r e} → _))

end KottwitzTriple

end Langlands.Shimura.PEL.KottwitzPointCount
