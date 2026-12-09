import Langlands.AbelianScheme.PrimeTraceBaseChange
import Langlands.AbelianVariety.FiniteField.EndomorphismCharacteristicPolynomial

/-! # Rationality of the prime Tate trace at geometric points of every characteristic -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false

noncomputable section

namespace Langlands.AbelianScheme

/-- On a finite-dimensional space the trace is minus the next coefficient of the
characteristic polynomial. -/
theorem trace_eq_neg_charpoly_nextCoeff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] (f : V →ₗ[F] V) :
    LinearMap.trace F V f = -f.charpoly.nextCoeff := by
  let b := Module.Free.chooseBasis F V
  rw [LinearMap.trace_eq_matrix_trace F b f, Matrix.trace_eq_neg_charpoly_nextCoeff,
    LinearMap.charpoly_toMatrix]

/-- A `ℚ`-linear map to `ℚ_[ℓ]` with rational values, as a `ℚ`-linear map to `ℚ`. -/
def ratLift {M : Type*} [AddCommGroup M] [Module ℚ M] {ℓ : ℕ} [Fact ℓ.Prime]
    (φ : M →ₗ[ℚ] ℚ_[ℓ]) (h : ∀ m, φ m ∈ (algebraMap ℚ ℚ_[ℓ]).range) : M →ₗ[ℚ] ℚ :=
  (LinearEquiv.ofInjective (Algebra.linearMap ℚ ℚ_[ℓ])
      (algebraMap ℚ ℚ_[ℓ]).injective).symm.toLinearMap ∘ₗ
    φ.codRestrict (LinearMap.range (Algebra.linearMap ℚ ℚ_[ℓ])) fun m => by
      obtain ⟨q, hq⟩ := h m
      exact ⟨q, hq⟩

theorem algebraMap_ratLift {M : Type*} [AddCommGroup M] [Module ℚ M] {ℓ : ℕ} [Fact ℓ.Prime]
    (φ : M →ₗ[ℚ] ℚ_[ℓ]) (h : ∀ m, φ m ∈ (algebraMap ℚ ℚ_[ℓ]).range) (m : M) :
    algebraMap ℚ ℚ_[ℓ] (ratLift φ h m) = φ m := by
  let e := LinearEquiv.ofInjective (Algebra.linearMap ℚ ℚ_[ℓ]) (algebraMap ℚ ℚ_[ℓ]).injective
  have := congrArg Subtype.val (e.apply_symm_apply
    (φ.codRestrict (LinearMap.range (Algebra.linearMap ℚ ℚ_[ℓ])) (fun m => by
      obtain ⟨q, hq⟩ := h m
      exact ⟨q, hq⟩) m))
  exact this

/-- At the algebraic closure of any field, the prime Tate trace of a rational endomorphism of
an abelian variety is rational, at every prime invertible in the field. -/
theorem primeEndomorphismTraceAt_specAlgebraicClosure_mem_range {k : Type u} [Field k] {g : ℕ}
    {A : AbelianScheme (Spec (.of k))} (hg : A.HasRelativeDimension g)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (f : End0 A) :
    primeEndomorphismTraceAt A (Scheme.specAlgebraicClosure k) ℓ f ∈
      (algebraMap ℚ ℚ_[ℓ]).range := by
  let := rationalTateAtClosure_finite hg hℓ
  change LinearMap.trace ℚ_[ℓ] _
    (Tate.PrimeAdic.rationalHomMap (Scheme.specAlgebraicClosure k) ℓ f.asHom) ∈ _
  generalize f.asHom = x
  induction x using TensorProduct.inductionOn with
  | tmul q f =>
      obtain ⟨P, -, hP⟩ := exists_rationalEndomorphismCharacteristicPolynomial hg
        (CategoryTheory.End.of f)
      refine ⟨q * -P.nextCoeff, ?_⟩
      rw [Tate.PrimeAdic.rationalHomMap_tmul, LinearMap.map_smul_of_tower,
        trace_eq_neg_charpoly_nextCoeff]
      erw [← hP ℓ hℓ]
      rw [Polynomial.nextCoeff_map (algebraMap ℚ ℚ_[ℓ]).injective, map_mul, map_neg,
        Algebra.smul_def]
  | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by
        rw [map_add (Tate.PrimeAdic.rationalHomMap _ ℓ), map_add (LinearMap.trace _ _), ← ha,
          ← hb, map_add]⟩

/-- **Rationality of the prime Tate trace.** At a geometric point of any characteristic, the
trace of a rational endomorphism of an abelian scheme on the rational prime Tate module is
rational, at every prime invertible on the base. -/
theorem primeEndomorphismTraceAt_mem_range {S : Scheme.{u}} (X : AbelianScheme S) {g : ℕ}
    (hg : X.HasRelativeDimension g) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ S) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : Γ(S, ⊤))) (f : End0 X) :
    primeEndomorphismTraceAt X (Over.mk s) ℓ f ∈ (algebraMap ℚ ℚ_[ℓ]).range := by
  have hunit : IsUnit (ℓ : Γ(Spec (.of Ω), ⊤)) := by
    simpa only [map_natCast] using hℓ.map s.appTop.hom
  have hℓΩ : (ℓ : Ω) ≠ 0 := by
    have h := hunit.map (Scheme.ΓSpecIso (.of Ω)).hom.hom
    simp only [map_natCast] at h
    exact h.ne_zero
  have hY := hasRelativeDimension_baseChange X g hg s
  let f' : End0 ((baseChange s).obj X) := CategoryTheory.End.of (rationalBaseChangeHom s f.asHom)
  have h1 := primeEndomorphismTraceAt_baseChange s X (Over.mk (𝟙 _)) ℓ f
  have hr : (Over.map s).obj (Over.mk (𝟙 (Spec (.of Ω)))) = Over.mk s := by
    change Over.mk ((𝟙 (Spec (.of Ω))) ≫ s) = Over.mk s
    rw [Category.id_comp]
  rw [hr] at h1
  have h2 := primeEndomorphismTraceAt_geometric ((baseChange s).obj X) (𝟙 _)
    (Scheme.specAlgebraicClosure Ω).hom ℓ hunit f'
  rw [← h1, h2]
  exact primeEndomorphismTraceAt_specAlgebraicClosure_mem_range hY ℓ hℓΩ f'

end Langlands.AbelianScheme
