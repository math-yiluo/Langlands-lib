import Langlands.TraceFormula.TwistedDiscrete.InducedHeightSection
import Langlands.Global.AdelicParabolicSliceAutomorphyStatement

/-! # Automorphy at a prescribed parabolic height -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

/-- Translation by the normalized split action to a fixed height preserves
automorphy on the parabolic quotient. -/
def HeightSectionAutomorphyStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
    {K : Subgroup (AdelicGroupPoints F G)}
    (hK : IsIwasawaCompact (fam.p J) K)
    (_ : IsIwasawaCompact (fam.p fam.bot) K) (_ : IsMaximalCompactSubgroup F G K)
    (_ : ∀ L, IsMaximalCompactSubgroup F (fam.M L)
      (K.comap (AdelicGroupPoints.map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom))
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hs : SmoothOfRelativeDimension d G.X.hom) (_ : IsClosedSubgroup rho)
    {ψ : AdelicGroupPoints F G → ℂ},
    let Kinf := K.comap (ofInfinite F G).toMonoidHom
    fam.IsAutomorphicOn hs Kinf rho J ψ →
      ∀ b : RealCharacterDual F (fam.P J),
        fam.IsAutomorphicOn hs Kinf rho J (heightSection fam J hK ψ b)

end Langlands.Stabilization.Spectral
