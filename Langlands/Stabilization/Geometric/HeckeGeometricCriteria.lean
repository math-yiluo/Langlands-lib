import Langlands.Stabilization.Geometric.EllipticRationality
import Langlands.Stabilization.Geometric.OrbitalGeneration

/-! # The two geometric comparisons on the domains of §7 -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}

/-- The prescribed space of smooth, compactly supported modulo the
central torus, finite type tests for a choice of compact at infinity. -/
def GeometricTests.IsHecke (T : GeometricTests ζ S) : Prop :=
  ∃ K : GeometricTests.ArchCompact Z S, T = GeometricTests.hecke ζ S T.arch T.center_mem K

/-- Normalized orbital sums, a stable subbasis, and a separating algebra
of multipliers for which the invariant distributions have finite order. -/
def DistributionBasis.NormalizedTests (D : DistributionBasis ζ S T) : Prop :=
  Nonempty D.RegularStableBasis ∧ ∃ (N : D.RegularNormalization) (M : D.StableMultipliers N),
    M.Separates ∧ M.FiniteOrder

namespace CoefficientFamilies

variable (C : CoefficientFamilies.{u,v,w,r} D)

/-- Expansions in a prescribed range, including the decomposition
over matching auxiliary tests and finiteness for a fixed test. -/
def ExpandsOn (k : GeometricRange) (E : Set D.Γ) (L : Set D.ΔE) : Prop :=
  C.Covers k E L ∧
  (∀ f, (Function.support (C.invariantTerm k f)).Finite ∧
    (Function.support (C.endoscopicTerm k f)).Finite ∧
    (Function.support (C.residualTerm k f)).Finite) ∧
  (∀ (f : T.space) (g : ∀ e, (C.proper.aux e).tests.space),
    (∀ e, (C.proper.aux e).Match f (g e)) →
    C.endoscopicForm k f =
      (∑ᶠ e, ((C.proper.aux e).weight : ℂ) * C.lowerForm k e (g e)) +
        if h : G.toMultipleGroup.IsQuasiSplit then C.residualForm k h f else 0) ∧
  (∀ f, C.invariantForm k f = ∑ᶠ γ ∈ E, C.invariantTerm k f γ) ∧
  (∀ f, C.endoscopicForm k f = ∑ᶠ γ ∈ E, C.endoscopicTerm k f γ) ∧
  ∀ h f, C.residualForm k h f = ∑ᶠ δ ∈ L, C.residualTerm k f δ

end CoefficientFamilies

/-- Both directions of the ordinary geometric criteria and their elliptic
versions on admissible Hecke tests, for the recursively constructed families. -/
def HeckeGeometricCriteriaStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F],
    (∀ (G : GlobalKGroup F) (Z : GlobalCentralTorus G) (ζ : Z.Character)
      (V : Finset (Place F)) (T : GeometricTests ζ V) (D : DistributionBasis ζ V T) (w : V),
      (T.StableCutoffs w → T.WeylCutoffs w) ∧
      (D.StableOrbitalKernels w → D.StableFibreKernels w)) ∧
    ∀ P : CoefficientSystem.{u,v,w,r} F, P.Inputs →
      (∀ i, (P.transfers i).Matches) →
      (∀ i e, ((P.transfers i).aux e).PreservesGlobalParts) →
      (∃! b, P.IsSolution b) ∧
      ∀ b, P.IsSolution b →
        (∀ i, let A := P.problem i (b i)
          A.C.GlobalEllipticParts ∧ A.C.ExpandsOn elliptic A.C.ΓEell A.C.ΔEell ∧
          (A.D.NormalizedTests → A.T.IsHecke → (∃ v : FinitePlace F, Sum.inr v ∈ A.V) →
            A.D.AdmissibleReplacement A.C.activeEllipticParts ∧ A.C.EllipticCriteria)) ∧
        ∀ L : ∀ i, OrbitalLevis (P.problem i (b i)),
          (∀ i, (L i).InvariantGenerated) →
          (∀ i j, ((L i).levi j).RestrictionLaws) →
          (∀ i e, (L i).InductionTransfer e (L (P.next i e))) →
          ∀ i, let A := P.problem i (b i)
            A.C.ExpandsOn orbital (L i).ΓE (L i).ΔE ∧
            (A.D.NormalizedTests →
              (A.C.CoefficientsAgree orbital (L i).ΓE ↔ A.C.FormsAgree orbital) ∧
              ∀ h, A.C.OffStableZero orbital (L i).ΔE ↔ A.C.ResidualStable orbital h)

end Langlands.Stabilization.Geometric
