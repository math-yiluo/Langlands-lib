import Langlands.Endoscopy.Truncation.PinnedEquivariance
import Langlands.Endoscopy.Truncation.KernelComparison

/-! # Pinned and ordinary truncation on the automorphic quotient for GL -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Truncation

open GroupScheme GroupScheme.GeneralLinear Global AdelicGroupPoints
  GeneralLinearStandardFamily Aubert.General.RationalPointFamily.GL

/-- A pinned involution exists in every rank and both it and the identity give
pointwise truncated comparisons on the canonical split-centre quotient. -/
def PinnedApplicationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ),
    let G := groupScheme (Fin n) (CommRingCat.of F)
    let i := diagonalTorus (Fin n) (CommRingCat.of F)
    let hG := isConnectedReductive_generalLinear F (Fin n)
    let hi := isMaximalSplitTorus_diagonalTorus (n := Fin n) F
    let hK := isIwasawaCompact_upper F n
    let hρ := bijective_restrictToTorus_upper F n
    haveI := hG.smooth
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    Nonempty (RelativeRootReflectionData i) ∧
    ∃ e : G ≅ G, IsPinned e ∧ ReversesBlocks e ∧
      ∀ D : RelativeRootReflectionData i,
        let b := adelicPointsIso F e
        let w := reverseParameter F n
        Compatible hG hi D hK hρ e (reverseCharacter F n) w ∧
        Equivariant hG hi D hK hρ b w ∧
        CentreAction hG hi D hK hρ b ∧
        KernelComparison hG hi D hK hρ b w ∧
        Equivariant hG hi D hK hρ (ContinuousMulEquiv.refl _) (LinearEquiv.refl ℝ _) ∧
        CentreAction hG hi D hK hρ (ContinuousMulEquiv.refl _) ∧
        KernelComparison hG hi D hK hρ (ContinuousMulEquiv.refl _) (LinearEquiv.refl ℝ _)

end Langlands.Endoscopy.Truncation
