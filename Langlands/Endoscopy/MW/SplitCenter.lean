import Langlands.GroupScheme.Rational.RelativeCentralDirections
import Langlands.GroupScheme.Rational.Characters

/-! # Split centers and real parameter spaces in a twisted chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace

universe u

namespace Langlands.Endoscopy.MW

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The largest split torus in the fixed center, characterized by factoring
all fixed central maps from split tori, including maps with kernel. -/
structure SplitCenter (θ : G ≅ G) where
  torus : CommGroupScheme (Spec (CommRingCat.of F))
  i : torus.toGrp ⟶ G
  central : IsCentralSplitTorus i
  fixed : i ≫ θ.hom = i
  universal : ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (f : S.toGrp ⟶ G),
    IsSplitTorus S.toGrp → IsCentral f → f ≫ θ.hom = f →
      ∃ u : S ⟶ torus, CommGroupScheme.groupHom u ≫ i = f

/-- MW's real parameter space, in the convention with real scalars on the left. -/
abbrev SplitCenter.parameters {θ : G ≅ G} (C : SplitCenter θ) := V C.torus

/-- Existence, uniqueness over the group, and comparison with the ordinary
split component on both cocharacters and their real span. -/
def SplitCenterStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} (θ : G ≅ G),
    (IsConnectedReductive G → Nonempty (SplitCenter θ)) ∧
    (∀ C D : SplitCenter θ,
      ∃! e : C.torus ≅ D.torus, CommGroupScheme.groupHom e.hom ≫ D.i = C.i) ∧
    (∀ C : SplitCenter θ, FiniteDimensional ℝ C.parameters) ∧
    (∀ [IsAffineHom G.X.hom] (C : SplitCenter θ) (A : CommGroupScheme (Spec (CommRingCat.of F)))
      (j : A.toGrp ⟶ G), IsSplitComponent j →
      ∃ (d : A ⟶ A) (u : C.torus ⟶ A),
        CommGroupScheme.groupHom d ≫ j = j ≫ θ.hom ∧
        CommGroupScheme.groupHom u ≫ j = C.i ∧
        Function.Injective (cocharacterMapInt u) ∧
        (∀ ν : cocharacterLattice A, ν ∈ LinearMap.range (cocharacterMapInt u) ↔ ν ≫ d = ν) ∧
        Function.Injective (cocharacterMapReal u) ∧
        (∀ v : V A, v ∈ LinearMap.range (cocharacterMapReal u) ↔ cocharacterMapReal d v = v)) ∧
    (∀ C : SplitCenter (Iso.refl G), IsSplitComponent C.i)

end Langlands.Endoscopy.MW
