import Langlands.Ngo.Hitchin.PointedSmoothLocus
import Langlands.Ngo.Hitchin.DeltaConstancy

/-! # The geometric defect on the greatest pointed stratum -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.GroupScheme
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace

universe u v w z

namespace Langlands.Ngo.Hitchin

section BaseChange

variable {B : Scheme.{u}} (X : Over B) {A S : Over B} {T C : Over X.left}
    (π : T ⟶ C) (a : Parameter X C A) (f : S ⟶ A)

/-- The map on cameral curves associated with a change of parameter. -/
def cameralReindex :
    (cameralCover X π ((Over.pullback X.hom).map f ≫ a)).left ⟶ (cameralCover X π a).left :=
  pullback.lift (pullback.fst π.left (((Over.pullback X.hom).map f ≫ a).left))
    (pullback.snd π.left (((Over.pullback X.hom).map f ≫ a).left) ≫
      ((Over.pullback X.hom).map f).left) (by
        exact (cameral_isPullback X π ((Over.pullback X.hom).map f ≫ a)).w.trans
          (Category.assoc _ ((Over.pullback X.hom).map f).left a.left).symm)

/-- The individual curve is the pullback of the cameral family. -/
theorem cameralReindex_isPullback :
    IsPullback (cameralReindex X π a f)
      ((cameralCover X π ((Over.pullback X.hom).map f ≫ a)).hom ≫ projection X S)
      ((cameralCover X π a).hom ≫ projection X A) f.left := by
  refine IsPullback.paste_vert ?_ (family_isPullback X f)
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (cameral_isPullback X π a)
  have he : cameralReindex X π a f ≫ cameralLift X π a =
      cameralLift X π ((Over.pullback X.hom).map f ≫ a) := pullback.lift_fst _ _ _
  rw [he]
  exact cameral_isPullback X π ((Over.pullback X.hom).map f ≫ a)

/-- Smoothness over a test parameter agrees with smoothness of the pullback
of the family to that parameter. -/
theorem smooth_cameralReindex_iff :
    Smooth ((cameralCover X π ((Over.pullback X.hom).map f ≫ a)).hom ≫ projection X S) ↔
      Smooth (pullback.snd ((cameralCover X π a).hom ≫ projection X A) f.left) := by
  have h := cameralReindex_isPullback X π a f
  constructor
  · intro hs
    rw [← h.isoPullback_inv_snd]
    infer_instance
  · intro hs
    rw [← h.isoPullback_hom_snd]
    infer_instance

end BaseChange

/-- Ngô, Lemma 5.6.4. Given the nonempty open of smooth cameral parameters,
the greatest pointed stratum has a rational point with smooth cameral fibre
and the geometric defect vanishes on that stratum. -/
def PointedTopDefectStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom],
    StacksIsProjective X.hom →
    ∀ (D : LineBundle X.left), 2 * (Curve.genus X : ℤ) < Curve.degree X D →
    ∀ (T C : Over X.left), HasSplitPresentation D C →
    ∀ (π : T ⟶ C) [IsFinite π.left] [Flat π.left] [Surjective π.left]
      (rs : C.left.Opens) [Etale (π.left ∣_ rs)], Surjective (rs.ι ≫ C.hom) →
    ∀ (A : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]
      (e : (schemeYoneda (Spec (CommRingCat.of k))).obj A ≅ base X C)
      (x : Over.mk (𝟙 _) ⟶ X) (V : A.left.Opens), (V : Set A.left).Nonempty →
      (∀ b : Parameter X C (Over.mk (𝟙 (Spec (CommRingCat.of k)))),
        (classify X e b).left (IsLocalRing.closedPoint k) ∈ V →
        Smooth ((cameralCover X π b).hom ≫ (family X _).hom ≫ X.hom)) →
    ∀ (Wₛ : GroupScheme X.left) [IsFinite Wₛ.X.hom] [Etale Wₛ.X.hom]
      (ρ : SchemeAction Wₛ T) (hπ : ρ.IsInvariant π)
      (W : Type v) [Group W] [Finite W] (Γ : Type w) [Group Γ] [Finite Γ] (φ : Γ →* MulAut W)
      (P : Over X.left) [IsFinite P.hom] [Etale P.hom] (F : DeckSections P Wₛ φ)
      (L : Type z) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
      (κ : SemidirectProduct W Γ φ →* (L ≃ₗ[ℤ] L)),
      letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
      let a := evaluation X e
      let m := fixedMark X x A
      let U := regularBase X rs a
      let f := forgetToRegular X rs a π m
      let Δ := cameralDelta X rs a ρ π hπ P F κ
      ∀ (N : Scheme.{u}) (p : N ⟶ U.left)
        (M : CameralNormalization X (regularParameter X rs a) ρ π hπ p), M.IsUniversal →
        ∀ (S : RadicialStratification (pointedNormalization X rs a π m p).hom)
          (i : S.strata.Index), IsTop i →
          (∃ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ pointedSpace X rs a π x,
            S.strata.label (z.left (IsLocalRing.closedPoint k)) = i ∧
            Smooth (pullback.snd
              ((cameralCover X π (regularParameter X rs a)).hom ≫ projection X U) (z.left ≫ f))) ∧
          ∀ y, S.strata.label y = i → deltaAtPoint U.left Δ (f y) = 0

end Langlands.Ngo.Hitchin
