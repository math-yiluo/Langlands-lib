import Langlands.Endoscopy.Classification.LocalPrincipalFactorLine
import Mathlib.Algebra.Polynomial.Roots

/-! # Regular scalars in a finite family of root products -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open SimultaneousTransfer
universe u v w

/-- Regularity of all χ-data arguments after multiplying the root norms by
integer powers of a split scalar. -/
def RootLine.RegularScalar {F : Type u} [Field F] (L : RootLine F) (b : Fˣ) : Prop :=
  ∀ α ∈ L.D.R, rootArgument (L.D.b α) (L.D.s α)
    (L.D.z α * Units.map (algebraMap F L.D.K).toMonoidHom b ^ L.weight α) (L.D.a α) ≠ 0

/-- Polynomial conditions on translated norms over a splitting field have
only finitely many exceptional parameters if the initial parameter works.
For a finite list of root products one polynomial over the base field
suffices, even when the splitting fields differ. -/
def RootRegularStatement : Prop :=
  ∀ {F : Type u} [Field F] (t : Fˣ),
    (∀ {K : Type v} [Field K] [Algebra F K] (P : Polynomial K) (z : Kˣ) (m : ℤ),
      P.eval (z : K) ≠ 0 → Set.Finite {a : Fˣ |
        P.eval ((z : K) * (algebraMap F K ((a / t : Fˣ) : F)) ^ m) = 0}) ∧
    (∀ {K : Type v} [Field K] [Algebra F K] {I : Type w} [Finite I]
      (m : I → ℤ) (c : I → K),
      (∀ i, ∃ a : Fˣ, (algebraMap F K ((a / t : Fˣ) : F)) ^ m i ≠ c i) →
      ∃ p : Polynomial F, p ≠ 0 ∧ ∀ a : Fˣ, p.eval (a : F) ≠ 0 ↔
        ∀ i, (algebraMap F K ((a / t : Fˣ) : F)) ^ m i ≠ c i) ∧
    ∀ {I : Type w} [Finite I] (L : I → RootLine F),
      ∃ p : Polynomial F, p.eval (t : F) ≠ 0 ∧
        ∀ a : Fˣ, p.eval (a : F) ≠ 0 → ∀ i, (L i).RegularScalar (a / t)

end Langlands.Endoscopy.Classification.PrincipalCuts
