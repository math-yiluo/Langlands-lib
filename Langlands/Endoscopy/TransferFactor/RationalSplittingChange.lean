import Langlands.Endoscopy.TransferFactor.WeilInnerFormCharZero
import Langlands.Endoscopy.TransferFactor.ArchInnerFormStatements

/-! # Changing the rational splitting of the simply connected cover -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

/-- Geometric conjugation of rational splitting data in the coordinates used by
LS (2.3). The conjugator `g` carries the second pinned torus to the first,
with the displayed identification of positive roots, coroots and Tits lifts.
Its Galois coboundary is central. -/
def IsSplittingConjugation {F K : Type u} [Field F] [Field K] [Algebra F K]
    {C : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom C.X.hom]
    [LocallyOfFiniteType C.X.hom] (d d' : GaloisPinningData F K C) : Prop :=
  IsRationalSplitting d ∧ IsRationalSplitting d' ∧
  ∃ (g : affinePoints C (CommAlgCat.of F K))
    (e : d'.toSplitPinning.torus ≅ d.toSplitPinning.torus) (j : d'.rootIndex ≃ d.rootIndex),
    (∀ σ : K ≃ₐ[F] K, g * (σ • g)⁻¹ ∈ Subgroup.center (affinePoints C (CommAlgCat.of F K))) ∧
    (∀ t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ d'.toSplitPinning.torus.toGrp.X,
      basePoints F K C (t ≫ (CommGroupScheme.groupHom e.hom).hom.hom ≫
        d.toSplitPinning.inclusion.hom.hom) =
        g * basePoints F K C (t ≫ d'.toSplitPinning.inclusion.hom.hom) * g⁻¹) ∧
    (∀ a, d'.toSplitPinning.base.IsPos a ↔ d.toSplitPinning.base.IsPos (j a)) ∧
    (∀ a, e.inv ≫ d'.toSplitPinning.rootDatum.root a = d.toSplitPinning.rootDatum.root (j a)) ∧
    (∀ a, d'.toSplitPinning.rootDatum.coroot a ≫ e.hom =
      d.toSplitPinning.rootDatum.coroot (j a)) ∧
    ∀ w n, IsTitsElement d.toSplitPinning w n →
      ∃ w' n', IsTitsElement d'.toSplitPinning w' n' ∧
        basePoints F K C n' = g⁻¹ * basePoints F K C n * g

namespace Weil

def InnerFormSplittingChangeStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G G' H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc dsc' : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (v : AbsoluteValue F ℝ)
    (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
    (u u' : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)),
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    IsSplittingConjugation dsc dsc' →
    IsBaseChangePointIso F K ψ →
    ∀ (γH γH' : affinePoints H (CommAlgCat.of F F))
      (γG γG' : affinePoints G' (CommAlgCat.of F F)) (r r' : ℂ),
      IsStronglyRegularPoint F K γG → IsStronglyRegularPoint F K γG' →
      IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u
        γH γG γH' γG' r →
      IsInnerFormRelativeFactorValue D q a₀ dsc' dG dH ℓ pair art jH s₀ sH v ψ u'
        γH γG γH' γG' r' →
      r = r'

end Weil

namespace Arch.Weil

def InnerFormSplittingChangeStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K]
    [IsSepClosure F K]
    [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G G' H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc dsc' : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (v : AbsoluteValue F ℝ)
    (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
    (u u' : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)),
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    IsSplittingConjugation dsc dsc' →
    IsBaseChangePointIso F K ψ →
    ∀ (γH γH' : affinePoints H (CommAlgCat.of F F))
      (γG γG' : affinePoints G' (CommAlgCat.of F F)) (r r' : ℂ),
      IsStronglyRegularPoint F K γG → IsStronglyRegularPoint F K γG' →
      Arch.IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u
        γH γG γH' γG' r →
      Arch.IsInnerFormRelativeFactorValue D q a₀ dsc' dG dH ℓ pair art jH s₀ sH v ψ u'
        γH γG γH' γG' r' →
      r = r'

end Arch.Weil

end Langlands.Endoscopy.TransferFactor
