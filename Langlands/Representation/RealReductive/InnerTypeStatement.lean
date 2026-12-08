import Langlands.Representation.RealReductive.InnerType
import Mathlib.Algebra.Lie.Abelian

/-!
# Inner type fixes the centres; connected real points give inner type

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` this module states, and does
not prove, three properties of the scope hypotheses `R.IsInnerType` and
`R.IsConnectedRealPoints` of the module `Langlands.Representation.RealReductive.InnerType`:

* `InnerTypeLieCenterStatement`: if `R` is of inner type, then every `Ad(g) = R.adjoint g`
  fixes the centre `LieAlgebra.center ℝ R.lieAlgebra` of the Lie algebra pointwise, so that
  `G = G⁺` in the notation of Wallach 1988, 2.2.1 (printed p. 48);
* `InnerTypeEnvelopingCenterStatement`: if `R` is of inner type, then every
  `R.envelopingAdjoint g` fixes the centre `R.envelopingCenter = Z(𝔤_ℂ)` of
  `UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra` pointwise (Wallach 1988, 3.4.1,
  printed p. 82: "if `G` is of inner type then `Z_G(𝔤) = Z(𝔤)`");
* `ConnectedRealPointsInnerTypeStatement`: connected real points imply inner type (the real
  points of a connected reductive group are of inner type; Vogan 1981, Example 0.1.4 (c),
  printed p. 3; Borel 1991, Corollary 18.3, printed p. 220, for the density of real points);

and `InnerTypeStatement`, their conjunction.
-/

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Inner type fixes the centre of the Lie algebra** (Wallach 1988, 2.2.1, printed p. 48,
`G⁺ = {g ∈ G | Ad(g)|_𝔷 = I}`; Borel–Wallach 2000, 0.3.1, printed p. 5): for every linear real
reductive group `R` of inner type, every `g : G` and every `X` in the centre
`LieAlgebra.center ℝ R.lieAlgebra` of its Lie algebra, `Ad(g) X = X`. -/
def InnerTypeLieCenterStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsInnerType →
      ∀ (g : G), ∀ X ∈ LieAlgebra.center ℝ R.lieAlgebra, R.adjoint g X = X

/-- **Inner type fixes the centre of the enveloping algebra** (Wallach 1988, 3.4.1, printed
p. 82, and 1.6.5, printed p. 34): for every linear real reductive group `R` of inner type,
every `g : G` and every `z` in the centre `R.envelopingCenter = Subalgebra.center ℂ U(𝔤_ℂ)`
of `UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra`, the extension
`R.envelopingAdjoint g` of `Ad(g)` to `U(𝔤_ℂ)` fixes `z`. -/
def InnerTypeEnvelopingCenterStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsInnerType →
      ∀ (g : G), ∀ z ∈ R.envelopingCenter, R.envelopingAdjoint g z = z

/-- **Connected real points give inner type** (Vogan 1981, Example 0.1.4 (c), printed p. 3;
Borel 1991, Corollary 18.3, printed p. 220): every linear real reductive group `R` with
`R.IsConnectedRealPoints` satisfies `R.IsInnerType`. -/
def ConnectedRealPointsInnerTypeStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsConnectedRealPoints → R.IsInnerType

/-- **Inner type and the centres; connected real points and inner type**: the conjunction of
`InnerTypeLieCenterStatement` (under inner type, `Ad(g)` fixes the centre of `𝔤`),
`InnerTypeEnvelopingCenterStatement` (under inner type, the extension of `Ad(g)` to
`U(𝔤_ℂ)` fixes `Z(𝔤_ℂ)`) and `ConnectedRealPointsInnerTypeStatement` (connected real points
imply inner type), at the same universes. -/
def InnerTypeStatement : Prop :=
  InnerTypeLieCenterStatement.{u, v} ∧ InnerTypeEnvelopingCenterStatement.{u, v} ∧
    ConnectedRealPointsInnerTypeStatement.{u, v}

end Langlands.RealReductive
