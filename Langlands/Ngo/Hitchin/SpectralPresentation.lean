import Langlands.Ngo.Hitchin.SpectralCover
import Langlands.Ngo.Hitchin.CoefficientFamily
import Langlands.Ngo.Hitchin.WeightedTwistProof
import Langlands.Ngo.Hitchin.SectionSpace
import Langlands.AlgebraicGeometry.Modules.PullbackUnit

/-! # Coefficient spaces for the spectral curve -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules

universe u

namespace Langlands.Ngo.Hitchin

/-- Positive diagonal weights on the relative affine space used in the
spectral construction give a split presentation by rank one modules. -/
def SpectralPresentationStatement : Prop :=
  ∀ (Y : Scheme.{u}) (n : ℕ) (w : Fin n → ℕ), (∀ i, 0 < w i) →
    let E := fun _ : ULift.{u} (Fin n) => SheafOfModules.unit Y.ringCatSheaf
    ∃ L : WeightedLinearization (Spectral.dilation Y w) E (fun i => w i.down),
      (∀ i, L.rank i = 1) ∧ EtaleSplit E L.rank ∧
      ∀ (Z : Over Y) (x : Z ⟶ Spectral.space Y n) (i : ULift.{u} (Fin n)),
        (pullbackUnitIso Z.hom).hom.app ⊤ (L.equiv Z x i) = Spectral.points Z n x i.down

/-- The coefficient of index `i` has weight `i.val + 1`. -/
theorem SpectralPresentationStatement.hasSplitPresentation
    (h : SpectralPresentationStatement.{u}) {Y : Scheme.{u}} (D : LineBundle Y) (n : ℕ) :
    HasSplitPresentation D (Spectral.coefficientBundle D n) := by
  obtain ⟨L, _, hs, _⟩ := h Y n Spectral.weight (fun i => Nat.succ_pos i.val)
  exact L.hasSplitPresentation weightedTwist hs D (scalarTwist _ D)

/-- Finite type representability for the base used in spectral normalization. -/
theorem SpectralPresentationStatement.sectionSpace (h : SpectralPresentationStatement.{u})
    (hS : SectionSpaceStatement.{u}) {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] (D : LineBundle X.left) (n : ℕ) :
    HasAffineSectionSpace X (Spectral.coefficientBundle D n) :=
  hS.of_split X (h.hasSplitPresentation D n)

end Langlands.Ngo.Hitchin
