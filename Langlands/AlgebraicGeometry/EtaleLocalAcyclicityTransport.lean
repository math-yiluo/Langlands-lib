import WeilConjectures.AlgebraicGeometry.Local.LocalAcyclicityAbelianSheaf
import WeilConjectures.AlgebraicGeometry.Morphisms.UniversalHomeomorphism
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Transport of relative local acyclicity

`AlgebraicGeometry.Etale.IsLocallyAcyclicAtRelative f x G` says that `f : X ⟶ S` is locally
acyclic relative to the abelian étale sheaf `G` at the geometric point `x`: for every geometric
point `t` of the strict henselization of `S` at the image of `x`, the canonical map from the
stalk `G_x` to the sections of `G` on the variety of vanishing cycles
`X_(x) ×_{S_(f x)} t` is bijective and the higher cohomology of `G` there vanishes
(Stacks, Tag 0GJP).

This file states six transport properties of this notion:

* it passes to retracts of the coefficient sheaf;
* it is local on the source and on the target for open immersions;
* it passes through the direct image along a finite morphism, when it holds at every
  geometric point above the given one;
* it is invariant under universal homeomorphisms of the source;
* for two sheaves with zero stalks at `x` whose restrictions to every variety of vanishing
  cycles at `x` are isomorphic, it holds for one if and only if it holds for the other.

The first holds because the canonical map and the cohomology groups are natural in the sheaf.
For an open immersion of the source or of the target, the strict henselizations, and with them
the varieties of vanishing cycles, do not change up to canonical isomorphism. For a finite
morphism `π : Z ⟶ X`, the base change of `π` to the strict henselization `X_(x)` decomposes into
the strict henselizations of `Z` at the geometric points above `x`. For a universal
homeomorphism `ρ : Z ⟶ W`, the strict henselization `Z_(z)` is the base change of `W_(z ≫ ρ)`
along `ρ`, so the induced maps between the varieties of vanishing cycles are universal
homeomorphisms; pullback along a universal homeomorphism identifies the small étale sites and
the étale cohomology (Stacks, Tag 04DZ). The sixth holds because for a sheaf with zero stalk
the condition only concerns the cohomology of its restrictions to the varieties of vanishing
cycles.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

/-- **Retracts.** If `G` is a retract of `G'` and `f` is locally acyclic relative to `G'` at
the geometric point `x`, then `f` is locally acyclic relative to `G` at `x`. -/
def LocallyAcyclicRetractStatement : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ X) (G G' : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (i : G ⟶ G') (r : G' ⟶ G), i ≫ r = 𝟙 G →
    Etale.IsLocallyAcyclicAtRelative f x G' → Etale.IsLocallyAcyclicAtRelative f x G

/-- **Open immersions of the source.** For an open immersion `j : V ⟶ X`, a geometric point `x`
of `V` and an abelian sheaf `G` on `X`, the composite `j ≫ f` is locally acyclic relative to
`j^* G` at `x` if and only if `f` is locally acyclic relative to `G` at `x ≫ j`. -/
def LocallyAcyclicSourceOpenImmersionStatement : Prop :=
  ∀ {V X S : Scheme.{u}} (j : V ⟶ X) [IsOpenImmersion j] (f : X ⟶ S)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ V)
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}),
    Etale.IsLocallyAcyclicAtRelative (j ≫ f) x
        ((Etale.upperStar AddCommGrpCat.{u + 1} j).obj G) ↔
      Etale.IsLocallyAcyclicAtRelative f (x ≫ j) G

/-- **Open immersions of the target.** For `f : X ⟶ S'` and an open immersion `j : S' ⟶ S`,
the composite `f ≫ j` is locally acyclic relative to `G` at `x` if and only if `f` is. -/
def LocallyAcyclicTargetOpenImmersionStatement : Prop :=
  ∀ {X S' S : Scheme.{u}} (f : X ⟶ S') (j : S' ⟶ S) [IsOpenImmersion j]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}),
    Etale.IsLocallyAcyclicAtRelative (f ≫ j) x G ↔ Etale.IsLocallyAcyclicAtRelative f x G

/-- **Finite direct images.** Let `π : Z ⟶ X` be finite, `f : X ⟶ S`, `x` a geometric point of
`X` and `H` an abelian sheaf on `Z`. If `π ≫ f` is locally acyclic relative to `H` at every
geometric point `z` of `Z` with `z ≫ π = x`, then `f` is locally acyclic relative to `π_* H`
at `x`. -/
def LocallyAcyclicFiniteDirectImageStatement : Prop :=
  ∀ {Z X S : Scheme.{u}} (π : Z ⟶ X) [IsFinite π] (f : X ⟶ S)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (H : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}),
    (∀ z : Spec (.of Ω) ⟶ Z, z ≫ π = x → Etale.IsLocallyAcyclicAtRelative (π ≫ f) z H) →
      Etale.IsLocallyAcyclicAtRelative f x ((Etale.lowerStar AddCommGrpCat.{u + 1} π).obj H)

/-- **Universal homeomorphisms.** For a universal homeomorphism `ρ : Z ⟶ W`, `h : W ⟶ S`, a
geometric point `z` of `Z` and an abelian sheaf `G` on `W`, the composite `ρ ≫ h` is locally
acyclic relative to `ρ^* G` at `z` if and only if `h` is locally acyclic relative to `G` at
`z ≫ ρ`. -/
def LocallyAcyclicUniversalHomeomorphismStatement : Prop :=
  ∀ {Z W S : Scheme.{u}} (ρ : Z ⟶ W) [IsUniversalHomeomorphism ρ] (h : W ⟶ S)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ Z)
    (G : Sheaf W.smallEtaleTopology AddCommGrpCat.{u + 1}),
    Etale.IsLocallyAcyclicAtRelative (ρ ≫ h) z
        ((Etale.upperStar AddCommGrpCat.{u + 1} ρ).obj G) ↔
      Etale.IsLocallyAcyclicAtRelative h (z ≫ ρ) G

/-- **Comparison on the varieties of vanishing cycles.** Let `G` and `G'` be abelian sheaves on
`X` whose stalks at the geometric point `x` are zero. If for every geometric point `t` of the
strict henselization of `S` at `x ≫ f` the restrictions of `G` and `G'` to the variety of
vanishing cycles `X_(x) ×_{S_(x ≫ f)} t` are isomorphic, then `f` is locally acyclic relative to
`G` at `x` if and only if it is locally acyclic relative to `G'` at `x`. -/
def LocallyAcyclicVanishingCyclesComparisonStatement : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ X) (G G' : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}),
    Limits.IsZero ((Scheme.pointSmallEtale x).sheafFiber.obj G) →
    Limits.IsZero ((Scheme.pointSmallEtale x).sheafFiber.obj G') →
    (∀ (Ω' : Type u) [Field Ω'] [IsAlgClosed Ω']
      (t : Spec (.of Ω') ⟶ Scheme.strictHenselizationScheme (x ≫ f)),
      Nonempty ((Etale.upperStar AddCommGrpCat.{u + 1}
          (Limits.pullback.fst (Etale.localAcyclicityStrictMap f x) t ≫
            Scheme.strictHenselizationStructuralMap x)).obj G ≅
        (Etale.upperStar AddCommGrpCat.{u + 1}
          (Limits.pullback.fst (Etale.localAcyclicityStrictMap f x) t ≫
            Scheme.strictHenselizationStructuralMap x)).obj G')) →
    (Etale.IsLocallyAcyclicAtRelative f x G ↔ Etale.IsLocallyAcyclicAtRelative f x G')

end Langlands.AlgebraicGeometry
