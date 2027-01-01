import Langlands.Global.EisensteinGenericInjectivity.Ray
import Langlands.Global.AdelicGroupRationalTopology
import Langlands.GroupScheme.Absolute.TripleCell
import Langlands.GroupScheme.Dynamic.NormalizedLimits

/-! # Detecting a rational open cell at one archimedean place -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Global.AdelicGroupPoints

open GroupScheme EisensteinGenericInjectivity

universe u

/-- A local open cell test suffices for rational three-factor unfolding, including
left and right unipotent translates and the inverse powers of the archimedean ray. -/
def RationalTripleCellStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {G V Z U : GroupScheme (Spec (CommRingCat.of F))} [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (j : V ⟶ G) (k : Z ⟶ G) (i : U ⟶ G),
    (Dynamic.unipotent (CommGroupScheme.groupHom
      (Gm.powerHom (Spec (CommRingCat.of F)) (-1)) ≫ χ)).IsRepresentedBy j →
    (Dynamic.centralizer χ).IsRepresentedBy k → (Dynamic.unipotent χ).IsRepresentedBy i →
    ∃ φ : RationalGroupPoints F Z × rationalSubgroup F V × rationalSubgroup F U → rationalSubgroup F G,
      Function.Injective φ ∧
      (∀ t y x, (φ (t, y, x) : AdelicGroupPoints F G) =
        (map F V G j y)⁻¹ * map F Z G k (rational F Z t) * map F U G i x) ∧
      ∀ (v : InfinitePlace F) (n : ℕ) (g : rationalSubgroup F G)
        (y : AdelicGroupPoints F V) (x : AdelicGroupPoints F U),
        (∃ (a : InfinitePlaceGroupPoints F V v) (b : InfinitePlaceGroupPoints F Z v)
          (c : InfinitePlaceGroupPoints F U v),
          atInfinitePlace F G v ((map F V G j y)⁻¹ * g.val * map F U G i x * (ray F χ 1)⁻¹ ^ n) =
            V.affinePointsTarget j (CommAlgCat.of F v.Completion) a *
            Z.affinePointsTarget k (CommAlgCat.of F v.Completion) b *
            U.affinePointsTarget i (CommAlgCat.of F v.Completion) c) → g ∈ Set.range φ

end Langlands.Global.AdelicGroupPoints
