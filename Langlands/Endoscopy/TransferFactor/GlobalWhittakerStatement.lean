import Langlands.Endoscopy.TransferFactor.GlobalWhittaker
import Langlands.Endoscopy.TransferFactor.GlobalProductStatement

/-! # The Whittaker-normalized product in standard endoscopy -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic Langlands.GroupScheme Langlands.Global

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

/-- The global epsilon multiplier has product one, and Whittaker-normalized
local factors have product the adelic factor on every strongly regular image. -/
def GlobalWhittakerStatement : Prop :=
  GlobalTorusTateNakayamaStatement → TorusLocalizationStatement →
  AdelicTorusNaturalityStatement → TorusVariationVanishingStatement →
  AdelicOrbitStatement → AdelicIndependenceStatement.{u,0} → AdelicPairingStatement →
  RootProductStatement.{0,0} → TorusProductStatement.{u,0} →
  GlobalProductStatement.{u} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {W : Type u} [Group W] [TopologicalSpace W]
    {Wv : Places F → Type} [∀ v, Group (Wv v)] [∀ v, TopologicalSpace (Wv v)]
    (p : LiftedTwist F G G) [IsAffineHom p.cover.X.hom] [LocallyOfFiniteType p.cover.X.hom]
    (E : TransferData F G H W Wv), IsRealization p E →
    ∀ (w : WhittakerData p E) (ε : TorusRootNumbers F), HasArtinProduct ε →
    HasFiniteProduct (w.epsilon ε) 1 ∧
    ∀ (γH : Lie.AffinePoints H F) (Δ : ∀ v, PlaceGroupPoints F G v → ℂ),
      IsWhittakerFamily w ε γH Δ → ∀ δ, IsAdelicImage p E γH δ →
        HasFiniteProduct (fun v => Δ v (AdelicGroupPoints.atPlace F G v δ)) (deltaA p E γH δ)

end Langlands.Endoscopy.TransferFactor.Global
