import Langlands.AlgebraicGeometry.SimultaneousNormalization
import Langlands.AlgebraicGeometry.SchemeFiberGeometry
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# The moduli problem of simultaneous normalizations

The family of covers in the spectral and cameral cases is finite flat over
a family of smooth curves and generically étale in each fibre.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Langlands.AlgebraicGeometry

/-- A finite flat surjection onto a smooth projective family of geometrically
connected curves, étale on one open dense in every fibre of the latter family. -/
def IsGenericallyEtaleCurveCover {Y X A : Scheme.{u}} (q : Y ⟶ X) (x : X ⟶ A) : Prop :=
  StacksIsProjective x ∧ Smooth x ∧
  SchemeFiberGeometry.NonemptyGeometricallyConnectedPureDimensionFibers 1 x ∧
  IsFinite q ∧ Flat q ∧ Surjective q ∧
    ∃ U : X.Opens, Etale (q ∣_ U) ∧ ∀ a : A, Dense (x.fiberι a ⁻¹' (U : Set X))

/-- An object over a parameter `a` of the groupoid of simultaneous normalizations. -/
structure NormalizationFamily {Y A S : Scheme.{u}} (y : Y ⟶ A) (a : S ⟶ A) where
  Z : Scheme.{u}
  ξ : Z ⟶ pullback y a
  normalization : IsSimultaneousNormalization (pullback.snd y a) ξ

namespace NormalizationFamily

variable {Y A S T : Scheme.{u}} {y : Y ⟶ A} {a : S ⟶ A} {b : T ⟶ A}

/-- The smooth proper source curve over the test scheme. -/
noncomputable def proj (M : NormalizationFamily y a) : M.Z ⟶ S :=
  M.ξ ≫ pullback.snd y a

/-- The source curve's map to the original family. -/
noncomputable def toFamily (M : NormalizationFamily y a) : M.Z ⟶ Y :=
  M.ξ ≫ pullback.fst y a

/-- A change of parameter, including a cartesian identification of the
normalizing curves compatible with their maps into the given family. -/
def IsCartesian (M : NormalizationFamily y a) (N : NormalizationFamily y b)
    (t : S ⟶ T) (v : M.Z ⟶ N.Z) : Prop :=
  t ≫ b = a ∧ v ≫ N.toFamily = M.toFamily ∧ IsPullback v M.proj N.proj t

/-- The universal object pulls back along every base map and each object
is its pullback by a unique pair of maps, including the identification upstairs. -/
def IsUniversal (N : NormalizationFamily y b) : Prop :=
  (∀ (R : Scheme.{u}) (r : R ⟶ T),
    ∃ (M : NormalizationFamily y (r ≫ b)) (v : M.Z ⟶ N.Z), M.IsCartesian N r v) ∧
  (∀ (R : Scheme.{u}) (c : R ⟶ A) (M : NormalizationFamily y c),
    ∃! p : (R ⟶ T) × (M.Z ⟶ N.Z), M.IsCartesian N p.1 p.2)

end NormalizationFamily

/-- Existence of a separated finite type fine moduli scheme over the parameter base. -/
def NormalizationModuliStatement : Prop :=
  ∀ (Y X A : Scheme.{u}) (q : Y ⟶ X) (x : X ⟶ A) [AlgebraicGeometry.IsNoetherian A],
    IsGenericallyEtaleCurveCover q x →
    ∃ (B : Scheme.{u}) (p : B ⟶ A) (N : NormalizationFamily (q ≫ x) p),
      IsSeparated p ∧ LocallyOfFiniteType p ∧ QuasiCompact p ∧ N.IsUniversal

end Langlands.AlgebraicGeometry
