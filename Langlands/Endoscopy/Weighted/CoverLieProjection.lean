import Langlands.Endoscopy.Weighted.ExponentialNaturalityProof
import Langlands.Endoscopy.Weighted.LeviDescentActualProof
import Langlands.GroupScheme.SimplyConnected.DerivedCover

/-! # Projection from a reductive Lie algebra to its simply connected summand -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.RationalLie

open GroupScheme MulAction LeviDescentActual
open scoped GroupScheme.Lie.FieldLie

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {i : H ⟶ G} {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}
  {p : Space G →ₗ[F] Space H}

/-- The differential splits with the Lie centre as complement. The central
component stays constant under conjugation, and on the topologically nilpotent
cone the hyperspecial unit can be tested on the other component alone. -/
structure IsCoverLieProjection (i : H ⟶ G) (M : LocalFieldIntegralModel F G)
    (N : LocalFieldIntegralModel F H) (p : Space G →ₗ[F] Space H) : Prop where
  leftInverse : Function.LeftInverse p (Lie.targetMapLieHom i F)
  kernel : ∀ X, p X = 0 ↔ ∀ Y : Space G, ⁅X, Y⁆ = 0
  invariant : ∀ (g : rationalPoints G) (X : Space G),
    g • X - Lie.targetMapLieHom i F (p (g • X)) = X - Lie.targetMapLieHom i F (p X)
  unit : ∀ X, IsTopNilpotent G X → (X ∈ lattice M ↔ p X ∈ lattice N)

namespace IsCoverLieProjection

variable (h : IsCoverLieProjection i M N p)
include h

theorem central (X Y : Space G) : ⁅X - Lie.targetMapLieHom i F (p X), Y⁆ = 0 := by
  apply (h.kernel _).mp _ Y
  rw [map_sub, h.leftInverse, sub_self]

theorem injOn (X : Space G) : Set.InjOn p (orbit (rationalPoints G) X) := by
  rintro _ ⟨g, rfl⟩ _ ⟨k, rfl⟩ e
  have a := (h.invariant g X).trans (h.invariant k X).symm
  rw [e] at a
  exact sub_left_inj.mp a

/-- The induced action on the derived summand agrees with the adjoint
representation of the covering group. -/
theorem equivariant [LocallyOfFiniteType G.X.hom] (g : rationalPoints H) (X : Space G) :
    p (rationalPoints.map i g • X) = g • p X := by
  let k := rationalPoints.map i g
  let f := Lie.targetMapLieHom i F
  have hz : p (k • (X - f (p X))) = 0 := by
    apply (h.kernel _).mpr
    intro Y
    obtain ⟨Z, rfl⟩ := (conjugation G k).surjective Y
    change ⁅k • (X - f (p X)), k • Z⁆ = 0
    rw [← smul_lie_rational, h.central, smul_zero_rational]
  change p (conjugation G k (X - f (p X))) = 0 at hz
  rw [map_sub, map_sub, sub_eq_zero] at hz
  refine hz.trans ?_
  change p (rationalPoints.map i g • Lie.targetMapLieHom i F (p X)) = _
  rw [smul_targetMapLieHom, h.leftInverse]

theorem orbit_unit {X : Space G} (hX : IsTopNilpotent G X) (g : rationalPoints G) :
    g • X ∈ lattice M ↔ p (g • X) ∈ lattice N := by
  apply h.unit
  have e : g • X = Lie.targetMapLinear (G.innerIso g).hom F X := by
    change adjoint G F (AffineWeil.sectionsCoeffEquiv F G g) X = _
    rw [Lie.targetMapLinear_innerIso]
    congr 2
    apply Over.OverMorphism.ext
    rw [AffineWeil.sectionsCoeffEquiv_left, constantPoint, Over.comp_left]
    change g.left = Spec.map (𝟙 (CommRingCat.of F)) ≫ g.left
    simp
  rw [e]
  exact hX.map _

end IsCoverLieProjection

/-- The Lie decomposition and hyperspecial test in Waldspurger §4.4 for
compatible reductive integral models of a group and its derived cover. -/
def CoverLieProjectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G D H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (d : D ⟶ G) (π : H ⟶ D), IsSimplyConnectedDerivedCover d π →
    ∀ (M : LocalFieldIntegralModel F G) (N : LocalFieldIntegralModel F H),
    IsReductive M.group → IsReductive N.group → Nonempty (N.Hom M (π ≫ d)) →
    N.integralPoints = M.integralPoints.comap (rationalPoints.map (π ≫ d)) →
    WaldspurgerGroupBound F G →
    ∃ p : Space G →ₗ[F] Space H, IsCoverLieProjection (π ≫ d) M N p

end Langlands.Endoscopy.Weighted.RationalLie
