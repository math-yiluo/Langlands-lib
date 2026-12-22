import Langlands.Endoscopy.TransferFactor.RelativeStatements
import Langlands.Endoscopy.TransferFactor.InvariantUniqueness

/-! # The centralizer of `γ_T` for admissible choices

For a strongly regular `γ_G` and admissible choices `c` for `(γ_H, γ_G)`, the centralizer of
the image `γ_T ∈ T(F)` of `γ_H` in `G(K)` lies in `T(K)`, where `T` is the maximal torus of `c`.
This is the hypothesis `CentralizerLeTorus` of `DeltaIIIOneValueEqStatement`, for the choice
`choiceWithTorus a₀ c.inclusion c.isMaximal` that `deltaZero` uses.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

/-- For strongly regular `γ_G` and admissible choices `c` for `(γ_H, γ_G)` (Langlands–Shelstad
§3, quasi-split `G`), the centralizer of `γ_T = c.image` in `G(K)` lies in `T(K)` for the maximal
torus `T` of `c`. -/
def ChoiceCentralizerLeTorusStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n),
    IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      CentralizerLeTorus F K (choiceWithTorus a₀ c.inclusion c.isMaximal) c.image

end Langlands.Endoscopy.TransferFactor
