import Langlands.Endoscopy.Weighted.LocalVertices

/-! # Heights on a centralizer and on the ambient group -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Plancherel
open scoped ValuativeRel CategoryTheory.MonObj

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G G' L L' : GroupScheme (Spec (CommRingCat.of F))}

/-- Valuation heights are natural for restriction of rational characters. -/
theorem valuationHeight_map (f : L' ⟶ L) (l : rationalPoints L') :
    valuationHeight L (rationalPoints.map f l) =
      (valuationHeight L' l).comp (characterRestrict f) := by
  refine AddMonoidHom.ext fun χ => ?_
  change -(((rationalCharacterValuation L (rationalPoints.map f l)).toAdd χ : ℤ) : ℝ) =
    -(((rationalCharacterValuation L' l).toAdd (characterRestrict f χ) : ℤ) : ℝ)
  rw [rationalCharacterValuation_characterRestrict]

/-- A parabolic `Q'` of `G'` with Levi `L'`, carried by `ψ : G' ⟶ G` into a parabolic
`Q` of `G` with Levi `L`, compatibly with the Levi factors. -/
structure ParabolicPair (B : IntegralModel ↥𝒪[F] F G) (B' : IntegralModel ↥𝒪[F] F G')
    (ψ : G' ⟶ G) (j : L ⟶ G) (j' : L' ⟶ G') where
  Q : LocalParabolic B j
  Q' : LocalParabolic B' j'
  levi : L' ⟶ L
  parabolic : Q'.P ⟶ Q.P
  map_levi : Q'.l ≫ parabolic = levi ≫ Q.l
  map_parabolic : parabolic ≫ Q.p = Q'.p ≫ ψ

namespace ParabolicPair

variable {B : IntegralModel ↥𝒪[F] F G} {B' : IntegralModel ↥𝒪[F] F G'} {ψ : G' ⟶ G}
  {j : L ⟶ G} {j' : L' ⟶ G'} (E : ParabolicPair B B' ψ j j')

/-- The height of `ψ(g') h` relative to `Q`, minus the height of `g'` relative to `Q'`
transported to the rational characters of `L`. -/
def heightDifference (g' : rationalPoints G') (h : rationalPoints G) :
    rationalCharacters L →+ ℝ :=
  E.Q.height (rationalPoints.map ψ g' * h) - (E.Q'.height g').comp (characterRestrict E.levi)

end ParabolicPair

/-- The height difference is invariant under left translation of the centralizer point by
the rational points of `Q'`. -/
def HeightDifferenceInvariantStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G G' L L' : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [IsAffineHom G'.X.hom] {B : IntegralModel ↥𝒪[F] F G} {B' : IntegralModel ↥𝒪[F] F G'}
    {ψ : G' ⟶ G} {j : L ⟶ G} {j' : L' ⟶ G'} (E : ParabolicPair B B' ψ j j'),
    IsConnectedReductive G' →
    ∀ (b : rationalPoints E.Q'.P) (g' : rationalPoints G') (h : rationalPoints G),
      E.heightDifference (rationalPoints.map E.Q'.p b * g') h = E.heightDifference g' h

end Langlands.Endoscopy.Weighted
