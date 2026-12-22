import Langlands.Endoscopy.TransferFactor.GlobalProduct

/-! # The Langlands–Shelstad adelic product formula -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic Langlands.GroupScheme Langlands.Global

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

/-- The product of the four rational terms, the product of the relative
factors, and LS Corollary 6.4.B on the strongly regular image locus. -/
def GlobalProductStatement : Prop :=
  GlobalTorusTateNakayamaStatement → TorusLocalizationStatement →
  AdelicTorusNaturalityStatement → TorusVariationVanishingStatement →
  AdelicOrbitStatement → AdelicIndependenceStatement.{u,0} → AdelicPairingStatement →
  RootProductStatement.{0,0} → TorusProductStatement.{u,0} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G G₀ H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G₀.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G₀.X.hom] [LocallyOfFiniteType H.X.hom]
    {W : Type u} [Group W] [TopologicalSpace W]
    {Wv : Places F → Type} [∀ v, Group (Wv v)] [∀ v, TopologicalSpace (Wv v)]
    (p : LiftedTwist F G G₀) [IsAffineHom p.cover.X.hom] [LocallyOfFiniteType p.cover.X.hom]
    (E : TransferData F G₀ H W Wv), IsRealization p E →
    (∀ {i γH δ} (a : PairData p E i γH δ), HasFiniteProduct a.part 1) ∧
    (∀ {i γH δ γH' δ'} (a : PairData p E i γH δ) (b : PairData p E i γH' δ')
      (m : RelativeData a b), HasFiniteProduct m.factor (d p E γH' δ' / d p E γH δ)) ∧
    ∀ (γH : Lie.AffinePoints H F) (Δ : ∀ v, PlaceGroupPoints F G v → ℂ),
      IsNormalizedFamily p E γH Δ → ∀ δ, IsAdelicImage p E γH δ →
        HasFiniteProduct (fun v => Δ v (AdelicGroupPoints.atPlace F G v δ)) (deltaA p E γH δ)

end Langlands.Endoscopy.TransferFactor.Global
