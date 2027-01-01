import Langlands.Geometry.Perverse.CleanLinePush
import Langlands.Geometry.Perverse.CriticalProjection
import Langlands.Geometry.Perverse.PunctureCoordinate

/-! # Compact Kummer pushforward after enlarging the field of constants -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived
set_option backward.isDefEq.respectTransparency false

variable {k E : Type u} [Field k] [Field E] [Fintype E]
    {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] [Fact (ringChar k).Prime]
    [Fact (ringChar E ≠ ℓ)] [Fact (ringChar E).Prime]
    {X Y U : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]

set_option maxHeartbeats 1500000 in
/-- Apply the clean line calculation over `E`, then view the same compact
pushforward over `k` via a common compactification. -/
lemma le_kummerShriek_over (f : Spec (.of E) ⟶ Spec (.of k)) [IsFinite f]
    (s : X.left ⟶ Spec (.of E)) [Smooth s] (hs : s ≫ f = X.hom)
    (p : Y ⟶ X) (q : Y.left ⟶ affineLine E)
    (c : IsPullback p.left q s (affineLine E ↘ Spec (.of E)))
    (j : U ⟶ Y) [IsOpenImmersion j.left] [IsAffineHom j.left]
    (b : U.left ⟶ (fourierPuncturedLine E).left)
    (cj : IsPullback j.left b q (puncturedLineInclusion E))
    (n : ℕ) [NeZero n] {ζ : E} (hζ : IsPrimitiveRoot ζ n)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (hχ : χ ≠ 1)
    (A : Db ℓ Y.left) (W : Y.left.Opens) (hc : Set.range j.left.base ∪ (W : Set Y.left) = Set.univ)
    (hl : IsDualizable ((pull ℓ W.ι).obj A).obj)
    (ha : le ℓ U.left 0 ((pull ℓ j.left).obj A ⊗
      (pull ℓ b).obj (boundedConstructibleKummerLine E ℓ n hζ χ))) :
    le ℓ X.left 0 ((boundedConstructibleLowerShriek ℓ (j ≫ p)).obj ((pull ℓ j.left).obj A ⊗
      (pull ℓ b).obj (boundedConstructibleKummerLine E ℓ n hζ χ))) := by
  have : QuasiCompact (s ≫ f) := hs.symm ▸ ‹QuasiCompact X.hom›
  have : IsSeparated (s ≫ f) := hs.symm ▸ ‹IsSeparated X.hom›
  have : QuasiCompact s := QuasiCompact.of_comp s f
  have : IsSeparated s := IsSeparated.of_comp s f
  have : LocallyOfFiniteType p.left := MorphismProperty.of_isPullback c.flip
    (inferInstanceAs (LocallyOfFiniteType (affineLine E ↘ Spec (.of E))))
  have : IsAffineHom p.left := MorphismProperty.of_isPullback c.flip
    (inferInstanceAs (IsAffineHom (affineLine E ↘ Spec (.of E))))
  let T := Over.mk s
  let V := Over.mk (p.left ≫ s)
  let D := Over.mk (j.left ≫ p.left ≫ s)
  let r : V ⟶ T := Over.homMk p.left rfl
  let u : D ⟶ V := Over.homMk j.left rfl
  have : Smooth T.hom := ‹Smooth s›
  have : QuasiCompact T.hom := ‹QuasiCompact s›
  have : IsSeparated T.hom := ‹IsSeparated s›
  have : LocallyOfFiniteType V.hom := inferInstanceAs (LocallyOfFiniteType (p.left ≫ s))
  have : QuasiCompact V.hom := inferInstanceAs (QuasiCompact (p.left ≫ s))
  have : IsSeparated V.hom := inferInstanceAs (IsSeparated (p.left ≫ s))
  have : LocallyOfFiniteType D.hom := inferInstanceAs (LocallyOfFiniteType (j.left ≫ p.left ≫ s))
  have : QuasiCompact D.hom := inferInstanceAs (QuasiCompact (j.left ≫ p.left ≫ s))
  have : IsSeparated D.hom := inferInstanceAs (IsSeparated (j.left ≫ p.left ≫ s))
  let B := (pull ℓ j.left).obj A ⊗ (pull ℓ b).obj (boundedConstructibleKummerLine E ℓ n hζ χ)
  have h := le_kummerShriek r q c u b cj n hζ χ hχ A W hc hl ha
  let C := compactificationOverField (u ≫ r)
  let e : (boundedConstructibleLowerShriek ℓ (u ≫ r)).obj B ≅
      (boundedConstructibleLowerShriek ℓ (j ≫ p)).obj B :=
    ObjectProperty.isoMk _ ((boundedConstructibleLowerShriekOfCompactificationCompatibility ℓ
      (f := u ≫ r) C).app B ≪≫ ((boundedConstructibleLowerShriekOfCompactificationCompatibility ℓ
      (f := j ≫ p) C).app B).symm) ≪≫
    (boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl ℓ
      (compactificationOverField (j ≫ p)) C).symm.app B
  exact (le ℓ X.left 0).prop_of_iso e h

end Langlands.Geometry.Perverse.WeightAmplification
