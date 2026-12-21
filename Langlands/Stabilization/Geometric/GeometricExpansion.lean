import Langlands.Stabilization.Geometric.GeometricForms
import Langlands.Stabilization.Geometric.CoefficientRecursion

/-! Geometric expansions and the two coefficient criteria in Lemma 7.2. -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange

namespace CoefficientFamilies

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}

/-- Equality of the two forms on all tests in the given range. -/
def FormsAgree (C : CoefficientFamilies D) (k : GeometricRange) : Prop :=
  ∀ f ∈ k.tests T, C.endoscopicForm k f = C.invariantForm k f

/-- Stability on the specified subspace of tests. -/
def ResidualStable (C : CoefficientFamilies D) (k : GeometricRange)
    (h : G.toMultipleGroup.IsQuasiSplit) : Prop :=
  ∀ f ∈ k.tests T, f ∈ D.stablyNull → C.residualForm k h f = 0

/-- The invariant and endoscopic coefficients agree on the indicated indices. -/
def CoefficientsAgree (C : CoefficientFamilies D) (k : GeometricRange) (E : Set D.Γ) : Prop :=
  ∀ γ ∈ E, k.allowed γ.1 → C.endoscopicCoordinates k γ.1 γ.2 = C.invariant k γ.1 γ.2

/-- The residual coefficients vanish off the stable basis in the given range. -/
def OffStableZero (C : CoefficientFamilies D) (k : GeometricRange) (L : Set D.ΔE) : Prop :=
  ∀ δ ∈ L, k.allowed δ.1 → δ ∉ D.Δ → C.residualCoordinates k δ.1 δ.2 = 0

end CoefficientFamilies

/-- The expansions, their relation to matching tests, and the comparison in
each direction. Only the deduction from forms to coefficients uses variation. -/
def GeometricExpansionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    (C : CoefficientFamilies.{u,v,w,r} D),
    (∀ k : GeometricRange, C.FormSupport k →
      IsLinearMap ℂ (C.invariantForm k) ∧ IsLinearMap ℂ (C.endoscopicForm k) ∧
      (∀ h, IsLinearMap ℂ (C.residualForm k h)) ∧
      (∀ f, (Function.support (C.invariantTerm k f)).Finite ∧
        (Function.support (C.endoscopicTerm k f)).Finite ∧
        (Function.support (C.residualTerm k f)).Finite) ∧
      (C.proper.Matches → ∀ (f : T.space) (g : ∀ e, (C.proper.aux e).tests.space),
        (∀ e, (C.proper.aux e).Match f (g e)) →
        C.endoscopicForm k f =
          (∑ᶠ e, ((C.proper.aux e).weight : ℂ) * C.lowerForm k e (g e)) +
            if h : G.toMultipleGroup.IsQuasiSplit then C.residualForm k h f else 0) ∧
      ∀ (E : Set D.Γ) (L : Set D.ΔE), C.Covers k E L →
        (∀ f, C.invariantForm k f = ∑ᶠ γ ∈ E, C.invariantTerm k f γ) ∧
        (∀ f, C.endoscopicForm k f = ∑ᶠ γ ∈ E, C.endoscopicTerm k f γ) ∧
        (∀ h f, C.residualForm k h f = ∑ᶠ δ ∈ L, C.residualTerm k f δ) ∧
        ((k = orbital ∨ ζ.WeylConstant V) →
          (C.CoefficientsAgree k E → C.FormsAgree k) ∧
          (∀ h, C.OffStableZero k L → C.ResidualStable k h)) ∧
        (ζ.WeylConstant V → D.LocalVariation k →
          (C.FormsAgree k ↔ C.CoefficientsAgree k E) ∧
          (D.StableSpan → ∀ h, C.ResidualStable k h ↔ C.OffStableZero k L))) ∧
    (C.EllipticInputs →
      C.Covers elliptic C.ΓEell C.ΔEell ∧
      (C.FormSupport elliptic → ζ.WeylConstant V → D.LocalVariation elliptic →
        D.StableSpan →
        (C.EllipticComparison ↔ C.FormsAgree elliptic ∧ ∀ h, C.ResidualStable elliptic h)))

end Langlands.Stabilization.Geometric
