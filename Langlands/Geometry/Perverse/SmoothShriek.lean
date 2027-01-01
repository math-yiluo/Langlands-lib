import Langlands.Geometry.Perverse.AffineShriekTests
import Langlands.Geometry.Perverse.ExternalUpper

/-! # The upper middle bound for smooth compact pushforward -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
  {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]

private lemma ge_smoothPush (f : Y ⟶ X) (d : ℕ) [SmoothOfRelativeDimension d f.left]
    (hs : PushStable ℓ f.left) {K : Db ℓ Y.left} {n : ℤ} (h : ge ℓ Y.left (-(n - d)) K) :
    ge ℓ X.left (-n) ((push ℓ f.left hs).obj K) := by
  intro A hA g
  have ha := le_pull_smooth ℓ X.hom f.left d A hA
  rw [show -n - 1 + d = -(n - d) - 1 by omega] at ha
  apply ((pullPush ℓ f.left hs).homEquiv A K).symm.injective
  exact (h _ ha _).trans (h _ ha _).symm

variable [Fact (ringChar k ≠ ℓ)] [Fact (ringChar k).Prime] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

set_option maxHeartbeats 1000000 in
/-- For a smooth map of relative dimension `d`, compact pushforward raises the upper
middle bound by at most `d`. -/
lemma le_smoothShriek (f : Y ⟶ X) (d : ℕ) [SmoothOfRelativeDimension d f.left]
    {K : Db ℓ Y.left} {n : ℤ} (h : le ℓ Y.left (n - d) K) :
    le ℓ X.left n ((boundedConstructibleLowerShriek ℓ f).obj K) := by
  have hs : PushStable ℓ f.left := boundedConstructible_rightDerivedLowerStar_obj ℓ f
  apply (middleDuality k ℓ X n _).2.1.mpr
  have hp := ge_smoothPush f d hs (n := n) ((middleDuality k ℓ Y (n - d) K).2.1.mp h)
  have hi := isIso_verdierExchange ℓ f K (dualizingComplex ℓ X)
  let e := ((boundedConstructibleHom ℓ Y).obj (Opposite.op K)).mapIso
    (upperShriekDualizingComplexIso ℓ f).symm
  let b := (boundedConstructibleLowerStar ℓ f).mapIso e ≪≫
    @asIso _ _ _ _ (verdierExchange ℓ f K (dualizingComplex ℓ X)) hi
  exact (ge ℓ X.left (-n)).prop_of_iso b hp

/-- On a relative affine line a complex of upper middle degree at most `-1` has
nonpositive compact pushforward. -/
lemma le_lineShriek (p : Y ⟶ X) (q : Y.left ⟶ affineLine k)
    (c : IsPullback p.left q X.hom (affineLine k ↘ Spec (.of k)))
    {K : Db ℓ Y.left} (h : le ℓ Y.left (-1) K) :
    le ℓ X.left 0 ((boundedConstructibleLowerShriek ℓ p).obj K) := by
  have : SmoothOfRelativeDimension 1 p.left :=
    MorphismProperty.of_isPullback c.flip (affineLine.smoothOfRelativeDimension_one k)
  apply le_smoothShriek p 1
  simpa only [Nat.cast_one, zero_sub] using h

end Langlands.Geometry.Perverse.WeightAmplification
