import Langlands.Stabilization.Spectral.LeviHeight
import Langlands.Stabilization.Spectral.LeviWeylCount

/-! # The coefficient of a regular rational normalizer class -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi LeviHeight LeviWeyl

section

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  (X : InducingParabolic D M) (θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G)
  (d : AdelicGroupPoints F G)

/-- The inverse absolute determinant on the height space modulo the full split centre. -/
def inverseLeviDet : ℝ :=
  |quotientDet (centralHeights X) (action X θ d - 1) (le_comap_action_sub_one X θ d)|⁻¹

/-- Weight at one rational conjugacy class, evaluated on a representative `dθ`. -/
def mwWeight : ℝ := (normalizerOrder X : ℝ)⁻¹ * inverseLeviDet X θ d

/-- Weight per semistandard Levi. Taking `θ = 1` gives Arthur (3.1.1). -/
def arthurWeight : ℝ :=
  (internalOrder X : ℝ) * (ambientOrder X : ℝ)⁻¹ * inverseLeviDet X θ d

end

/-- The coefficient on a regular class is the weight of any representative, and the
rational Weyl count converts it to the sum of the semistandard weights. -/
def ProperCoefficientStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M)
    (θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G)
    (q : RegularClass (leviDatum X θ))
    (d : twistedNormalizer (rationalSubgroup F G) (leviDatum X θ).MF θ),
    (⟦d⟧ : TwistedClass (rationalSubgroup F G) (leviDatum X θ).MF θ) = q.val →
    (leviDatum X θ).coefficient q.val = mwWeight X θ d.val ∧
    (LeviWeylCountStatement → 0 < mwWeight X θ d.val ∧
      mwWeight X θ d.val = (orbitSize X : ℝ) * arthurWeight X θ d.val)

end Langlands.Stabilization.Spectral
