import Langlands.Endoscopy.TransferFactor.WeilInnerFormCharZero
import Langlands.Endoscopy.TransferFactor.WeilDatumEquivalence

/-! # The relative factor of an inner form under equivalence of data -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- The equivalence assertion at the end of Langlands–Shelstad §4.4 for the
relative factor of §3.7. In the matrix model, transport the dual embedding
and the two Weil sections by the same conjugation. This includes dual-side
automorphisms when the two endoscopic data coincide. -/
def InnerFormRelativeFactorEquivalenceCharZeroStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D D' : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G G' H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (v : AbsoluteValue F ℝ) (x : ComplexGL L.n)
    (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
    (u u' : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)),
    D.IsEquivalence D' x →
    Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    IsBaseChangePointIso F K ψ →
    ∀ (γH γH' : affinePoints H (CommAlgCat.of F F))
      (γG γG' : affinePoints G' (CommAlgCat.of F F)) (r r' : ℂ),
      IsStronglyRegularPoint F K γG → IsStronglyRegularPoint F K γG' →
      IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u
        γH γG γH' γG' r →
      IsInnerFormRelativeFactorValue D' q a₀ dsc dG dH ℓ pair art (conjEmbedding x jH)
        (conjSection x s₀) (conjSection x sH) v ψ u' γH γG γH' γG' r' →
      r = r'

end Langlands.Endoscopy.TransferFactor.Weil
