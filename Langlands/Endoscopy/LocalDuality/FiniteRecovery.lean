import Langlands.Endoscopy.TwistedConjugacy
import Langlands.GroupScheme.GaloisCocycleConstruction
import Langlands.GroupScheme.Rational.LocalTorusH1FinitenessStatement
import Langlands.GroupScheme.SimplyConnected.LocalCocycleVanishingStatement
import Mathlib.FieldTheory.Galois.Profinite

/-! # Continuous cocycles and finite Galois covers -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.AlgebraicGeometry Langlands.GroupScheme TwistedConjugacy
open scoped CategoryTheory.MonObj

universe u

/-- Recover a locally constant cocycle on the original affine points from a scheme
cocycle over a finite Galois subextension, with equality before passage to classes.
The middle condition is in the rational-point coordinates of the base change. -/
def ContinuousFiniteRecoveryStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsGalois F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (c : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (G.affinePoints (CommAlgCat.of F K))),
    (IsLocallyConstant c.val ↔
      IsFiniteGaloisCocycle F K G (fun σ =>
        (GaloisPointComparison.baseChangeCoeffEquiv F K G).symm (c.val σ))) ∧
    (IsLocallyConstant c.val ↔
      ∃ (E : FiniteGaloisIntermediateField F K)
        (ξ : GroupScheme.Cocycle G (GaloisCocycle.cover F E)),
        ∀ σ : K ≃ₐ[F] K, GaloisPoint.relativeExtend F E K G
          (GaloisCocycle.value ξ (σ.restrictNormal E)) = c.val σ)

/-- Vanishing for continuous classes of simply connected groups over local fields
in either characteristic, for any Galois coefficient extension. -/
def SimplyConnectedH1Statement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (K : Type u) [Field K] [Algebra F K] [IsGalois F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom],
    IsSimplyConnected G →
      ∀ c : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (G.affinePoints (CommAlgCat.of F K)),
        IsLocallyConstant c.val → Quotient.mk _ c = neutral _ _

/-- The finite-cover comparison and its local vanishing consequence. -/
def LocalCocycleComparisonStatement : Prop :=
  ContinuousFiniteRecoveryStatement.{u} ∧ SimplyConnectedH1Statement.{u}

end Langlands.Endoscopy.LocalDuality
