import Langlands.Stabilization.Spectral.LeviHeight

/-! # Height transport and regularity for algebraic twists -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace LeviHeight

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]

local notation "H" => AdelicGroupPoints F G

/-- An algebraic automorphism whose restriction to the real split centre has finite order. -/
def IsGeometricTwist (θ : H ≃* H) : Prop :=
  (∃ t : G ≅ G, ∀ g, θ g = AdelicGroupPoints.map F G G t.hom g) ∧
    ∃ n : ℕ, 0 < n ∧ ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G, θ^[n] z = z

/-- The height space of the fixed split centre of the twisted group. -/
def twistedCentralHeights (X : InducingParabolic D M) (θ : H ≃* H) :
    Submodule ℝ (Fin X.n → ℝ) :=
  Submodule.span ℝ (height X '' {m | let z := AdelicGroupPoints.map F M G (X.l ≫ X.p) m
                                    z ∈ RestrictionSplitCentre.canonicalSubgroup F G ∧ θ z = z})

/-- No nonzero class modulo the fixed central heights is fixed by `dθ`. -/
def IsMWRegular (X : InducingParabolic D M) (θ : H ≃* H) (d : H) : Prop :=
  ∀ x, action X θ d x - x ∈ twistedCentralHeights X θ → x ∈ twistedCentralHeights X θ

end LeviHeight

open LeviHeight

/-- On actual parabolic presentations the height criterion detects properness, and each
rational twisted normalizer acts by a uniquely determined height automorphism. Its
regularity modulo the twisted centre is equivalent to the smaller determinant test. -/
def LeviHeightActionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M)
    (θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G), IsGeometricTwist θ →
    let L := leviDatum X θ
    (L.IsProper ↔ L.MF ≠ rationalSubgroup F G) ∧
    ∀ d ∈ twistedNormalizer (rationalSubgroup F G) L.MF θ,
      (∃! B, IsAction X θ d B) ∧ Function.Bijective (action X θ d) ∧
      twistedCentralHeights X θ = centralHeights X ⊓ LinearMap.ker (action X θ d - 1) ∧
      (IsMWRegular X θ d ↔ L.det d ≠ 0)

end Langlands.Stabilization.Spectral
