import Langlands.Endoscopy.Truncation.PinnedHeight
import Langlands.Endoscopy.Truncation.Equivariance

/-! # The pinned comparison at the standard compact subgroup of GL -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Truncation

open GroupScheme GroupScheme.GeneralLinear Global AdelicGroupPoints
  GeneralLinearStandardFamily Aubert.General.RationalPointFamily.GL

universe u

/-- The GL block and height comparison in the format for Arthur truncation. -/
def PinnedCompatibilityStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (e : groupScheme (Fin n) (CommRingCat.of F) ≅ groupScheme (Fin n) (CommRingCat.of F)),
    IsPinned e → ReversesBlocks e →
    ∀ D : RelativeRootReflectionData (diagonalTorus (Fin n) (CommRingCat.of F)),
      Compatible (isConnectedReductive_generalLinear F (Fin n))
        (isMaximalSplitTorus_diagonalTorus F) D (isIwasawaCompact_upper F n)
        (bijective_restrictToTorus_upper F n) e (reverseCharacter F n) (reverseParameter F n)

/-- The pointwise equivariance formula at the standard Iwasawa compact. -/
def PinnedEquivarianceStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (e : groupScheme (Fin n) (CommRingCat.of F) ≅ groupScheme (Fin n) (CommRingCat.of F)),
    IsPinned e → ReversesBlocks e →
    ∀ D : RelativeRootReflectionData (diagonalTorus (Fin n) (CommRingCat.of F)),
      haveI := (isConnectedReductive_generalLinear F (Fin n)).smooth
      Equivariant (isConnectedReductive_generalLinear F (Fin n))
        (isMaximalSplitTorus_diagonalTorus F) D (isIwasawaCompact_upper F n)
        (bijective_restrictToTorus_upper F n) (adelicPointsIso F e) (reverseParameter F n)

/-- Both the geometric matching of standard parabolics and the operator comparison. -/
def PinnedTransportStatement : Prop :=
  PinnedCompatibilityStatement.{u} ∧ PinnedEquivarianceStatement.{u}

end Langlands.Endoscopy.Truncation
