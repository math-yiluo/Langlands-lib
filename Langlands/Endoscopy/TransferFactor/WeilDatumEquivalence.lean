import Langlands.Endoscopy.TransferFactor.WeilRelativeStatements
import Langlands.Endoscopy.TransferFactor.DatumEquivalence

/-! # Transfer factor of an equivalent datum on the Weil domain

The statement uses `Weil.IsQuasiSplitTransferData` and the unchanged transfer factor formulas.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Langlands–Shelstad, end of §4.4 ("it is only the equivalence class of `(H, 𝓗, s, ξ)` that
matters for the definition of `Δ`"), for quasi-split `G`. Let `x ∈ Ĝ` be an equivalence from `D`
to `D'`: `x 𝓗 x⁻¹ = 𝓗'` and `x s x⁻¹ ∈ Z(Ĝ) s'`. The fixed data `jH`, `s₀`, `sH` of `D` are carried
to `D'` by conjugation by `x`. Then for strongly regular `γ_G`, `Δ_0(γ_H, γ_G)` for `D`, at
admissible choices, equals `Δ_0(γ_H, γ_G)` for `D'` with the conjugated data, at admissible
choices. For `D' = D` the equivalences are the elements of `Aut(D)`. -/
def DeltaZeroEquivalenceStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D D' : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (v : AbsoluteValue F ℝ) (x : ComplexGL L.n),
    D.IsEquivalence D' x →
    Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c c' : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D' q a₀ dsc dG dH ℓ pair art (conjEmbedding x jH) (conjSection x s₀)
        (conjSection x sH) γH γG c' →
      deltaZero D q a₀ dsc pair s₀ sH v γG c =
        deltaZero D' q a₀ dsc pair (conjSection x s₀) (conjSection x sH) v γG c'

end Langlands.Endoscopy.TransferFactor.Weil
