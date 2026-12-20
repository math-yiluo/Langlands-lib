import Langlands.Endoscopy.Weighted.LocalOrbit
import Langlands.Endoscopy.Weighted.HyperspecialUnit

/-! # Weighted Lie orbital integrals on intermediate rational Levi subgroups -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}

private local instance leviPointTop {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] :
    TopologicalSpace (rationalPoints H) := rationalPointTopology F H.X

local instance leviPointMeas {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] :
    MeasurableSpace (rationalPoints H) := borel _

/-- An intermediate rational Levi subgroup `M ≤ L ≤ G` seen from the special
base point of `B`. The integral subgroup of the model of `L` is the
intersection of `L(F)` with the integral subgroup of `B`, and the rational
parabolics of `L` with Levi `M` are enumerated with their Iwasawa coverings. -/
structure LeviTerm (B : IntegralModel ↥𝒪[F] F G) (i : M ⟶ G) where
  L : GroupScheme (Spec (CommRingCat.of F))
  [affineHom : IsAffineHom L.X.hom]
  [affine : IsAffine L.X.left]
  [finiteType : LocallyOfFiniteType L.X.hom]
  [smooth : Smooth L.X.hom]
  k : L ⟶ G
  j : M ⟶ L
  inclusion : j ≫ k = i
  levi : ∃ (Q : GroupScheme (Spec (CommRingCat.of F))) (q : Q ⟶ G) (l : L ⟶ Q),
    IsParabolicSubgroup q ∧ IsRationalLeviSubgroup l ∧ l ≫ q = k
  model : IntegralModel ↥𝒪[F] F L
  compact : model.integralPoints = B.integralPoints.comap (rationalPoints.map k)
  parabolics : LocalParabolics model j

attribute [instance] LeviTerm.affineHom LeviTerm.affine LeviTerm.finiteType LeviTerm.smooth

namespace LeviTerm

variable {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G} (T : LeviTerm B i)

local instance : IsTopologicalGroup (rationalPoints T.L) := rationalPoint_isTopologicalGroup F T.L

/-- The Haar measure on `L(F)` giving the integral subgroup of the model mass one. -/
abbrev haar : Measure (rationalPoints T.L) := RationalLie.groupHaar T.model

variable [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]

/-- The image in the Lie algebra of `L` of a vector of the Lie algebra of `M`. -/
def point (x : RationalLie.Space M) : RationalLie.Space T.L :=
  Lie.targetMapLinear T.j F x

local instance (x : RationalLie.Space M) :
    MeasurableSpace (LeftQuotient (stabilizer (rationalPoints T.L) (T.point x))) := borel _

variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The weighted Lie orbital integral `J^L_M(x, f)`: the square-root
discriminant of `x` in `L` times the integral over `T_x(F) \ L(F)` of the
Arthur hull volume of the projected rational Iwasawa heights of `L`, against
the test evaluated on the conjugates of `x`. The stabilizer of `x` in `L(F)`
must lie in `M(F)`. -/
def integral (pr : (rationalCharacters M →+ ℝ) →ₗ[ℝ] V) (dv : Measure V) [dv.IsAddHaarMeasure]
    (x : RationalLie.Space M)
    (h : stabilizer (rationalPoints T.L) (T.point x) ≤ (rationalPoints.map T.j).range)
    (ν : Measure (LeftQuotient (stabilizer (rationalPoints T.L) (T.point x))))
    (f : RationalLie.Space T.L → ℂ) : ℂ :=
  weightedLieIntegral F (rationalPoints T.L) (T.point x) ν dv
    (T.parabolics.vertices pr _ h) f

end LeviTerm

end Langlands.Endoscopy.Weighted
