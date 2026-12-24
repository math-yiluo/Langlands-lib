import Langlands.Stabilization.Geometric.InvariantExtraction
import Langlands.Stabilization.Geometric.RealizedTransfers

/-! # Ordinary geometric recursion from invariant forms and realized transfers -/

noncomputable section

open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type} [Field F] [NumberField F]

/-- Both the setting and the proper transfers are those of the same
ordinary global datum and its simultaneous choices. -/
def GeometricSetting.Realized (A : GeometricSetting F) (P : ProperTransfers.{0,0,0,0} A.D) : Prop :=
  ∃ (S : Setting F) (Z : GlobalCentralTorus S.G) (ζ : Z.Character) (V : Finset (Place F))
    (T : GeometricTests ζ V) (D : DistributionBasis ζ V T) (R : RealizedTransfers (S := S) D),
    S.CoefficientIndependenceStatement ∧ (∀ c, (R.entry c).Inputs) ∧
      (⟨A, P⟩ : Σ B : GeometricSetting F, ProperTransfers.{0,0,0,0} B.D) =
        ⟨⟨S.G, Z, ζ, V, T, D⟩, R.proper⟩

/-- The orbital form is always used. The elliptic form is supplied at
sets selected for the large-set expansion, each containing a finite place. -/
def GeometricSetting.UsesRange (A : GeometricSetting F) (large : Prop) (k : GeometricRange) : Prop :=
  k = orbital ∨ (large ∧ ∃ v : FinitePlace F, Sum.inr v ∈ A.V)

/-- Data before determining any coefficients. The large-set condition
is fixed at a set of places across the entire auxiliary recursion. -/
structure OrdinaryFamily (F : Type) [Field F] [NumberField F] where
  settings : Set (GeometricSetting F)
  large : Finset (Place F) → Prop
  transfers : ∀ i : ↥settings, ProperTransfers.{0,0,0,0} i.val.D
  closed : ∀ (i : ↥settings) (e : (transfers i).reps.Index),
    i.val.auxiliary ((transfers i).aux e) ∈ settings
  form : ∀ (i : ↥settings) (k : GeometricRange), i.val.UsesRange (large i.val.V) k →
    ↥(k.tests i.val.T) →ₗ[ℂ] ℂ

namespace OrdinaryFamily

variable (A : OrdinaryFamily F)

/-- Invariant forms with scalar expansions, realized transfers, local
normalizations, bounded preimages and preservation of global parts. -/
structure Inputs : Prop where
  hecke : ∀ i : ↥A.settings, i.val.T.IsHecke
  normalized : ∀ i : ↥A.settings, i.val.D.NormalizedTests
  expansion : ∀ (i : ↥A.settings) k h, ∃ a, i.val.D.InvariantSeries k (A.form i k h) a
  realized : ∀ i : ↥A.settings, i.val.Realized (A.transfers i)
  bounded : ∀ i e, ((A.transfers i).aux e).BoundedPreimages
  global : ∀ i e, ((A.transfers i).aux e).PreservesGlobalParts

abbrev Coordinates := ∀ i : ↥A.settings, GeometricRange → ∀ p, i.val.D.gamma p →₀ ℂ

/-- Coordinates extracted from the supplied forms. A range omitted at
a setting is filled with zeros so that both recursions have a common type. -/
def Extracts (a : A.Coordinates) : Prop :=
  ∀ i k, (∀ h, i.val.D.Recovers k (A.form i k h) (a i k)) ∧
    (¬ i.val.UsesRange (A.large i.val.V) k → a i k = 0)

/-- The system with the extracted coordinates as its invariant input. -/
def system (a : A.Coordinates) : CoefficientSystem.{0,0,0,0} F :=
  ⟨A.settings, A.transfers, a, A.closed⟩

/-- The invariant and endoscopic comparisons on precisely the test
subspace of the supplied invariant form, with a separate stability criterion. -/
def Criteria (i : ↥A.settings) (k : GeometricRange) (h : i.val.UsesRange (A.large i.val.V) k)
    (C : CoefficientFamilies.{0,0,0,0} i.val.D) (E : Set i.val.D.Γ) (L : Set i.val.D.ΔE) : Prop :=
  C.ExpandsOn k E L ∧
  (∀ f : ↥(k.tests i.val.T), C.invariantForm k f.val = A.form i k h f) ∧
  (C.CoefficientsAgree k E ↔ ∀ f : ↥(k.tests i.val.T), C.endoscopicForm k f.val = A.form i k h f) ∧
  ∀ hG, C.OffStableZero k L ↔ C.ResidualStable k hG

/-- The solution uses the inherited coefficients on each smaller
auxiliary group. The ordinary domains come from the given Levi inductions. -/
def Conclusions (a : A.Coordinates) : Prop :=
  let P := A.system a
  P.Inputs ∧ (∀ i, (P.transfers i).Matches) ∧
  (∀ i e, (P.next i e).val.G.inductionRank < i.val.G.inductionRank) ∧
  (∃! b, P.IsSolution b) ∧ ∀ b, P.IsSolution b →
    (∀ i, P.Supported i (b i)) ∧
    (∀ i h, let C := P.families i (b i)
      A.Criteria i elliptic h C C.ΓEell C.ΔEell) ∧
    ∀ L : ∀ i, OrbitalLevis (P.problem i (b i)),
      (∀ i, (L i).InvariantGenerated) →
      (∀ i j, ((L i).levi j).RestrictionLaws) →
      (∀ i e, (L i).InductionTransfer e (L (P.next i e))) →
      ∀ i, A.Criteria i orbital (Or.inl rfl) (P.families i (b i)) (L i).ΓE (L i).ΔE

end OrdinaryFamily

/-- Simultaneous construction from the two forms of §2, followed by the
geometric criteria of §7 for the resulting coefficients. -/
def OrdinaryRecursionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (A : OrdinaryFamily F), A.Inputs →
    (∃! a, A.Extracts a) ∧ ∀ a, A.Extracts a → A.Conclusions a

end Langlands.Stabilization.Geometric
