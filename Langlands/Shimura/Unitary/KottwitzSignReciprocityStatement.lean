import Langlands.GroupScheme.KottwitzSignProductFormulaStatement
import Langlands.GroupScheme.Examples.SU3RootParametersQuadratic
import Langlands.Shimura.Unitary.Signature
import Langlands.Shimura.Unitary.UnitaryGroupScheme

/-! # Kottwitz sign reciprocity for unitary groups -/

noncomputable section

universe u

namespace Langlands.Shimura.FiniteUnitary

open AlgebraicGeometry CategoryTheory NumberField Algebra IsDedekindDomain
open GroupScheme GroupScheme.SU3Root
open scoped TensorProduct

set_option autoImplicit false

/-- The actual real signature, witnessed by an involution-preserving scalar-extension chart. -/
def HasUnitaryRealSignature {k B : Type u} [Field k] [NumberField k] [Ring B] [Algebra k B]
    (σ : AlgebraInvolution k B) (w : {w : InfinitePlace k // w.IsReal}) (d a : ℕ) : Prop :=
  letI : Algebra k ℝ := (InfinitePlace.embedding_of_isReal w.2).toAlgebra
  a ≤ d ∧ ∃ e : (ℝ ⊗[k] B) ≃ₐ[ℝ] Matrix (Fin d) (Fin d) ℂ,
    ∀ x, e (σ.baseChange ℝ x) = signatureAdjoint d a (e x)

/-- The real sign of a degree `d` unitary group with signature `(a, d-a)`. -/
def unitarySignatureSign (d a : ℕ) : ℂ :=
  (-1) ^ ((d / 2) * (d - d / 2) + a * (d - a))

open Classical in
/-- At complex places the sign is one. At real places the signature supplies its exponent. -/
def unitaryInfiniteSign {k : Type u} [Field k] [NumberField k]
    (d : ℕ) (a : {w : InfinitePlace k // w.IsReal} → ℕ) (w : InfinitePlace k) : ℂ :=
  if h : w.IsReal then unitarySignatureSign d (a ⟨w, h⟩) else 1

/-- The rank sign at a finite place in the complex scalars of the orbital integrals. -/
def unitaryFiniteSign {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    (q : QuasiSplitInnerForm G) : ℂ :=
  ((kottwitzRankSign q : ℤ) : ℂ)

/-- The norm-one group of the actual unitary algebra. -/
def unitaryReciprocityGroup {k K B : Type u} [Field k] [Field K] [Algebra k K]
    [IsQuadraticExtension k K] [Ring B] [Algebra k B] [Algebra K B] [IsScalarTower k K B]
    [FiniteDimensional K B] (σ : AlgebraInvolution k B) : GroupScheme (Spec (CommRingCat.of k)) := by
  letI : FiniteDimensional k K :=
    Module.finite_of_finrank_eq_succ (IsQuadraticExtension.finrank_eq_two k K)
  letI : FiniteDimensional k B := FiniteDimensional.trans k K B
  let b := (Module.finBasis k B).reindex (Equiv.ulift.{u}.symm)
  exact AlgebraInvolution.SchemeModel.unitaryGroupScheme b σ

/-- The product formula for the unitary group of a central simple algebra over a
quadratic extension with totally complex upper field. Real signs use the actual
signatures and the finite signs come from quasi-split inner-form presentations. -/
def UnitaryKottwitzSignProductFormulaStatement : Prop :=
  ∀ (k K B : Type u) [Field k] [NumberField k] [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra k K] [IsQuadraticExtension k K] [Ring B] [Algebra k B] [Algebra K B]
    [IsScalarTower k K B] [FiniteDimensional K B] [Algebra.IsCentral K B] [IsSimpleRing B]
    (σ : AlgebraInvolution k B),
    (∀ x : K, σ (algebraMap K B x) = algebraMap K B (conjugation k K x)) →
    ∀ (d : ℕ), Module.finrank K B = d ^ 2 →
      let G := unitaryReciprocityGroup (K := K) σ
      ∀ (qf : ∀ v : HeightOneSpectrum (𝓞 k),
          QuasiSplitInnerForm (baseChangeField G (v.adicCompletion k)))
        (a : {w : InfinitePlace k // w.IsReal} → ℕ),
        (∀ w, HasUnitaryRealSignature σ w d (a w)) →
        {v | unitaryFiniteSign (qf v) ≠ 1}.Finite ∧
          (∏ᶠ v, unitaryFiniteSign (qf v)) * ∏ w, unitaryInfiniteSign d a w = 1

end Langlands.Shimura.FiniteUnitary
