import Langlands.Global.AdelicTruncatedEisensteinAsymptoticsStatement
import Langlands.Global.AdelicIntertwiningOperator
import Langlands.Global.ArthurParabolicSpaces

/-! # Intertwining operators of Weyl elements fixing a wall

For standard parabolic subgroups `P_S`, `P_{S₂}` and a simple root `α ∉ S`, let `(ws, cs)`
present an element `s ∈ Ω(S, S₂)` that fixes pointwise the hyperplane `⟨μ, α^∨⟩ = 0` of
`𝔞_S^*` (read in `𝔞_0^*`). Then `M(s, λ)` does not change when `λ` is translated by a parameter
`δ` with `⟨δ, α^∨⟩ = 0`, on left `U_S(𝔸)M_S(F)`-invariant functions.

This is the case `L = M_{S ∪ {α}}`, of rank one relative to `M_S`, of Arthur's formula (1.3)
(Arthur 1982, §1, p.1293; Lapid 2011, §8, p.328): after restriction to the Levi `L`, `M(s, λ)` is
an intertwining operator of `L`, so it depends only on the projection of `λ` onto
`(𝔞_S^L)^*_ℂ`. For the Library's operator, an integral over a quotient of `U_{S₂}(𝔸)`, the
reason is a height computation in `P_{S ∪ {α}}`: `s` has a representative in
`M_{S ∪ {α}}(F)`, and the height of `P_{S ∪ {α}}` is unchanged by that rational point and by
the unipotent integration variable.

* `StandardIntertwiningWallShiftStatement`: the proposition. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

/-- **Intertwining operators of wall-fixing Weyl elements, rank one relative to `M_S`** (after
Arthur 1982, §1, (1.3); Lapid 2011, §8, p.328). Let `F` be a number field, `G` connected
reductive with a maximal split torus `i : T → G` and a generic cocharacter `ν`, `D` reflection
data, `S`, `S₂` standard indices with a retraction `π₂` of the Levi of `P_{S₂}`, and `(ws, cs)` a
Weyl conjugation from `P_S` to `P_{S₂}`. Let `α ∈ Δ_0 ∖ S` be such that `μ ↦ s μ` fixes every
`μ ∈ 𝔞_S^*` with `⟨μ, α^∨⟩ = 0` (both read in `𝔞_0^*` by restriction to the torus). Then for
every compact subgroup `K` of `G(𝔸)` with `P_S(𝔸)K = P_{S₂}(𝔸)K = G(𝔸)`, every left
`U_S(𝔸)M_S(F)`-invariant `φ`, all parameters `μ` and all `δ ∈ 𝔞_{S,ℂ}^*` with `⟨δ, α^∨⟩ = 0`,
and all `g`, `M(s, μ + δ)φ(g) = M(s, μ)φ(g)`. -/
def StandardIntertwiningWallShiftStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i),
    IsGenericCocharacter i ν →
  ∀ (D : RelativeRootReflectionData i) (S S₂ : StandardIndex hG hi ν)
    (π₂ : Standard.parabolicScheme i ν S₂.roots ⟶ Standard.leviScheme i ν S₂.roots),
    Standard.leviToParabolic i ν S₂.roots ≫ π₂ = 𝟙 (Standard.leviScheme i ν S₂.roots) →
  ∀ (ws : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (cs : Standard.leviScheme i ν S₂.roots ⟶ Standard.leviScheme i ν S.roots),
    IsWeylConjugation (Standard.parabolicHom i ν S.roots) (Standard.leviToParabolic i ν S.roots)
      (Standard.parabolicHom i ν S₂.roots) (Standard.leviToParabolic i ν S₂.roots) ws cs →
  ∀ α ∈ simpleFinset ν hG hi \ S.1,
    (∀ mu : RealCharacterParameter F (Standard.parabolicScheme i ν S.roots),
      pair T (restrictToTorus F i ν S.roots mu) (corootVector D α) = 0 →
        restrictToTorus F i ν S₂.roots
            (realWeylParameter (Standard.leviToParabolic i ν S.roots) cs π₂ mu) =
          restrictToTorus F i ν S.roots mu) →
  ∀ (K : Subgroup (AdelicGroupPoints F G))
    (hKS : IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
    (hKS₂ : IsIwasawaCompact (Standard.parabolicHom i ν S₂.roots) K)
    (φ : AdelicGroupPoints F G → ℂ),
    IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (Standard.parabolicHom i ν S.roots)
      (Standard.unipotentToParabolic i ν S.roots) (Standard.leviToParabolic i ν S.roots)) φ →
  ∀ (mu delta : ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots)),
    complexParameterPairing F _ delta (toCharacterDual F i ν S.roots (corootVector D α)) = 0 →
  ∀ g : AdelicGroupPoints F G,
    hKS.intertwiningOperator hKS₂ (Standard.unipotentToParabolic i ν S.roots)
        (Standard.leviToParabolic i ν S.roots) (Standard.unipotentToParabolic i ν S₂.roots) cs
        π₂ ws φ (mu + delta) g =
      hKS.intertwiningOperator hKS₂ (Standard.unipotentToParabolic i ν S.roots)
        (Standard.leviToParabolic i ν S.roots) (Standard.unipotentToParabolic i ν S₂.roots) cs
        π₂ ws φ mu g

end Langlands.Global
