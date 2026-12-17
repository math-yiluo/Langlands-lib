import Langlands.Ngo.Hitchin.PointedEvaluation
import Langlands.Ngo.Hitchin.CameralNormalization
import Langlands.Ngo.Hitchin.SplitCameral
import Langlands.Ngo.Hitchin.SplitAction
import Langlands.AlgebraicGeometry.StratifiedMonodromy

/-! # The marked split cameral family over the pointed base -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry

universe u v w

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {T C : Over X.left}
  (rs : C.left.Opens) (a : Parameter X C A) (π : T ⟶ C) (x : Over.mk (𝟙 B) ⟶ X)

/-- The pointed scheme at a fixed mark, viewed over the ground base. -/
abbrev pointedSpace : Over B :=
  Over.mk (forgetLift X rs a π (fixedMark X x A) ≫ A.hom)

/-- The tautological parameter on the pointed scheme. -/
def pointedParameter : Parameter X C (pointedSpace X rs a π x) :=
  (Over.pullback X.hom).map (Over.homMk (forgetLift X rs a π (fixedMark X x A))
    (by rfl) : pointedSpace X rs a π x ⟶ A) ≫ a

/-- The tautological toral lift on the pointed scheme. -/
abbrev pointedToralLift : (pointedSpace X rs a π x).left ⟶ T.left :=
  pointedLift X rs a π (fixedMark X x A) ≫ cameralLift X π a

variable {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}

/-- The deck action is simply transitive on each geometric fibre and every
frame identifies the abstract Weyl group with the corresponding geometric group. -/
def DeckSections.IsSplitting {Y : Scheme.{u}} {P : Over Y} {H : GroupScheme Y}
    (F : DeckSections P H φ) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (z : Spec (CommRingCat.of K) ⟶ Y),
    (∀ p p' : Over.mk z ⟶ P, ∃! d : D, p' = p ≫ (F.deck d).asIso.hom) ∧
    ∀ p : Over.mk z ⟶ P, Function.Bijective (fun w => p ≫ F.coord w)

variable {P : Over X.left} {H : GroupScheme X.left} (F : DeckSections P H φ)
  (ρ : SchemeAction H T) (hπ : ρ.IsInvariant π)

/-- The semidirect product action in the frame of the splitting cover. -/
abbrev splitCameralAction : SemidirectProduct W D φ →* Aut (splitCameralCover X P π a) :=
  (F.pullback (family X A).hom).action (cameralAction X a ρ π hπ)

/-- A point of the split curve above the given parameter, with prescribed
coordinates in the toral scheme and the splitting cover. -/
def IsSplitMark {R : Scheme.{u}} (s : R ⟶ A.left) (t : R ⟶ T.left) (r : R ⟶ P.left)
    (b : R ⟶ (splitCameralCover X P π a).left) : Prop :=
  b ≫ (splitCameralCover X P π a).hom ≫ projection X A = s ∧
  b ≫ splitCameralFst X P π a ≫ cameralLift X π a = t ∧
  b ≫ splitCameralSnd X P π a ≫ pullback.fst P.hom (family X A).hom = r

/-- Over the pointed scheme the split family is a marked cover for the
semidirect product, with the tautological toral coordinate and fixed frame.
The invertibility assumption involves only the Weyl group. -/
def MarkedSplitCameralStatement : Prop :=
  ∀ (k : Type u) [Field k] (X A : Over (Spec (CommRingCat.of k)))
    (T C : Over X.left) (π : T ⟶ C) [IsFinite π.left] [Flat π.left] [Surjective π.left]
    (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
    (H : GroupScheme X.left) [IsFinite H.X.hom] [Etale H.X.hom]
    (ρ : SchemeAction H T) (hπ : ρ.IsInvariant π), SimplyTransitiveOver X rs π ρ →
    ∀ (W : Type v) [Group W] [Finite W] (D : Type w) [Group D] [Finite D]
      (φ : D →* MulAut W) (P : Over X.left) [IsFinite P.hom] [Etale P.hom] [Surjective P.hom]
      (F : DeckSections P H φ), F.IsSplitting → IsUnit (Nat.card W : k) →
    ∀ (a : Parameter X C A) (x : Over.mk (𝟙 _) ⟶ X)
      (r : Spec (CommRingCat.of k) ⟶ P.left), r ≫ P.hom = x.left →
      let S := pointedSpace X rs a π x
      let c := pointedParameter X rs a π x
      let Y := splitCameralCover X P π c
      let L := IsSplitMark X c π (𝟙 S.left) (pointedToralLift X rs a π x) (S.hom ≫ r)
      IsFinite Y.hom ∧ Flat Y.hom ∧ Surjective Y.hom ∧ (∃! b, L b) ∧
      ∃ M : MarkedCoverFamily (a := S.hom) (x := X.hom) Y.hom (SemidirectProduct W D φ),
        M.action = splitCameralAction X c π F ρ hπ ∧ M.regular = regularOpen X rs c ∧
        M.point = x.left ∧ L M.mark

end Langlands.Ngo.Hitchin
