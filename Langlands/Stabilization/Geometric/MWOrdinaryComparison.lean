import Langlands.Stabilization.Geometric.MWClassLocalization
import Langlands.Stabilization.Geometric.MWWeightedTransport
import Langlands.Stabilization.Geometric.MWIntegralLevels
import Langlands.Stabilization.Geometric.MWGoodPosition

/-! # The ordinary hyperspecial comparison from class and integral formulas -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.BruhatTits.SpecialCompact

universe u

namespace Langlands.Stabilization

open Descent.GeometricCoefficients Descent.GeometricCoefficients.Input
open Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

namespace Geometric.DistributionBasis

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ V} (D : DistributionBasis ζ V T) (p : ζ.Part V)

/-- Stable indices over a single geometric part. -/
abbrev stableEntries := {d : D.delta p // (⟨p,d⟩ : D.ΔE) ∈ D.Δ}

/-- Forget the index and view a stable basis element as a distribution. -/
def stableForm (d : D.stableEntries p) : T.space →ₗ[ℂ] ℂ := (D.B p d.val).val

end Geometric.DistributionBasis

namespace Descent.GeometricCoefficients

attribute [local instance] localAffine localSchemeAffine localTopology

/-- At the added places test the row condition only on transporters which
fix the prescribed split subtori after moving the levels into good position. -/
def Input.PositionedTables (B C : Input F V) (e : B.X = C.X) (W : Finset (Place F))
    (D : ∀ v : ↥(added V W), UnitPlace v.val (localGroup B.X v.val))
    (Q : (∀ v : ↥(added V W), Units v.val) → Prop) : Prop :=
  ∃ (A : ∀ v : ↥(added V W), CommGroupScheme (Spec (CommRingCat.of (AtPlace F (.inr v.val)))))
    (i : ∀ v, (A v).toGrp ⟶ localGroup B.X v.val), (∀ v, IsSplitSubtorus (i v)) ∧
    let K := fun v : ↥(added V W) => (B.levels v.val (outside v)).val.K
    let L := fun v : ↥(added V W) => C.levelIn B.X e.symm v.val (outside v)
    ∀ g h : ∀ v : ↥(added V W), rationalPoints (localGroup B.X v.val),
    (∀ v, Positioned (i v) (K v) (g v) ∧ Positioned (i v) (L v) (h v)) →
    ∀ r : ∀ v, rationalPoints (D v).adj,
    (∀ v, (D v).hp.innerAction.act (r v) '' (K v : Set _) = (L v : Set _)) →
    (∀ v, let y := (h v ≫ (D v).p.hom.hom) * r v * (g v ≫ (D v).p.hom.hom)⁻¹
          ∀ (Z : Over (Spec (CommRingCat.of (AtPlace F (.inr v.val))))) (z : Z ⟶ (A v).X),
            (D v).hp.innerAction.act ((D v).adj.constantPoint y Z) (z ≫ (i v).hom.hom) =
              z ≫ (i v).hom.hom) →
    Q (fun v => ⟨_, D v, K v, L v, r v⟩)

namespace System

variable (S : System.{u} F V)

/-- Ordinary coordinates before localization and the change of variables.
The stable labels used in the second table may be chosen separately at
each enlargement. -/
structure PresentedPair (i j : S.Inner) (e : (S.input i.val).X = (S.input j.val).X) where
  G : GlobalKGroup F
  group : G = (S.input i.val).X.base.G
  q : G.toMultipleGroup.IsQuasiSplit
  Z : GlobalCentralTorus G
  ζ : Z.Character
  T : GeometricTests ζ V
  D₁ : DistributionBasis ζ V T
  D₂ : DistributionBasis ζ V T
  A : PermittedSetting (F := F) ⟨G,Z,ζ,V,T,D₁⟩
  B : PermittedSetting (F := F) ⟨G,Z,ζ,V,T,D₂⟩
  classes : ∀ (O : (S.input i.val).Class) (R : (S.input j.val).Class), HEq O R →
    ∃ (P : Finset (ζ.Part V)) (a : (S.input i.val).ordinary.Q → T.space)
      (b : (S.input j.val).ordinary.Q → T.space) (cut : T.space → T.space),
      (∀ f g, HEq f g → a f = b g) ∧
      Nonempty (S.ClassLocalization i O (A.U.problem A.i) P a cut) ∧
      Nonempty (S.ClassLocalization j R (B.U.problem B.i) P b cut)
  stable : ∀ p, Set.range (D₁.stableForm p) = Set.range (D₂.stableForm p)
  rows : ∀ (p : ζ.Part V) (W₀ : Finset (Place F)), ∃ W, W₀ ⊆ W ∧ ∃ h : V ⊆ W,
    (S.input i.val).AgreeOutside (S.input j.val) W →
    ∃ D : ∀ v : ↥(added V W), UnitPlace v.val (localGroup (S.input i.val).X v.val),
    (S.input i.val).PositionedTables (S.input j.val) e W D fun base =>
      ∃ (X : UnramifiedLeviSystem.{0,0,0}) (t : ∀ r, X.endo r → ℂ)
        (E : X.Expansion) (E' : (X.withTransferred t).Expansion)
        (Λ : Type) (_ : Fintype Λ) (P : X.EllipticTable (D₁.stableEntries p) Λ)
        (b : D₁.stableEntries p → D₂.stableEntries p),
        (∀ d, D₂.stableForm p (b d) = D₁.stableForm p d) ∧
        Nonempty (IntegralTransport base P E E') ∧
        A.Fits q p Subtype.val h P X.transferred ∧ B.Fits q p (fun d => (b d).val) h P t

end System
end Descent.GeometricCoefficients

/-- Untwisted hyperspecial comparison using individual integral level
descriptions, class cutoffs and quotient integrals at the added places. -/
def MWOrdinaryComparisonStatement : Prop :=
  MWIntegralLevelsStatement → MWClassLocalizationStatement.{u} →
  MWGoodPositionStatement → HyperspecialAdjointPositionStatement.{0} →
  HyperspecialUnitStatement.{0,0} → HarmonicAnalysis.AdjointInnerHaarStatement.{0} →
  MWWeightedTransportStatement →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} (S : System.{u} F V),
    (∀ i : S.Inner, (S.input i.val).Ordinary) →
    (∀ i : S.Inner, (S.input i.val).IntegralLevels) →
    (∀ (i j : S.Inner) (h : (S.input i.val).RelatedLevels (S.input j.val)),
      Nonempty (S.PresentedPair i j h.1)) →
    S.OrdinaryUnitInputs ∧
    (MWOrdinaryHyperspecialStatement.{u} → UntwistedLevelConjugacyStatement →
      MWUnitTransferStatement.{u} → OrdinaryRestrictionStatement.{u} → OrdinaryRecursionStatement →
      HyperspecialIndependenceStatement.{0,0,0,0,0,0,0,0} → OrdinaryHyperspecialStatement →
      S.HyperspecialStatement)

end Langlands.Stabilization
