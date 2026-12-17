import Langlands.Ngo.Hitchin.MarkedSplitCameral
import Langlands.Ngo.Hitchin.PointedStratification

/-! # Simultaneous normalization after pointing and splitting -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry

universe u v w

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} (X : Over B) {S : Over B} {T C : Over X.left}
  (a : Parameter X C S) (π : T ⟶ C) {W : Type v} [Group W] {D : Type w} [Group D]
  {φ : D →* MulAut W} {P : Over X.left} {H : GroupScheme X.left} (F : DeckSections P H φ)
  (ρ : SchemeAction H T) (hπ : ρ.IsInvariant π)

/-- The split action regarded as an action over the parameter scheme. -/
abbrev splitParameterAction : SemidirectProduct W D φ →*
    Aut (Over.mk ((splitCameralCover X P π a).hom ≫ projection X S)) :=
  ((Over.map (projection X S)).mapAut (splitCameralCover X P π a)).comp
    (splitCameralAction X a π F ρ hπ)

/-- The pointed split curve maps to the cameral curve over the regular base
by forgetting the frame, retaining the toral coordinate and forgetting the lift
in the parameter. -/
def IsPointedSplitProjection [Smooth X.hom] (rs : C.left.Opens) (P : Over X.left)
    (x : Over.mk (𝟙 B) ⟶ X)
    (h : (splitCameralCover X P π (pointedParameter X rs a π x)).left ⟶
      (cameralCover X π (regularParameter X rs a)).left) : Prop :=
  let c := pointedParameter X rs a π x
  let u := regularParameter X rs a
  h ≫ cameralLift X π u = splitCameralFst X P π c ≫ cameralLift X π c ∧
  h ≫ (cameralCover X π u).hom ≫ projection X (regularBase X rs a) =
    (splitCameralCover X P π c).hom ≫ projection X (pointedSpace X rs a π x) ≫
      forgetToRegular X rs a π (fixedMark X x S)

/-- The normalization of the pointed split family is obtained by a cartesian
square from any relative equivariant normalization on the regular base. -/
def PointedSplitNormalizationStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom],
    StacksIsProjective X.hom →
    ∀ (A : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]
      (T C : Over X.left) (π : T ⟶ C) [IsFinite π.left] [Flat π.left] [Surjective π.left]
      (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
      (H : GroupScheme X.left) [IsFinite H.X.hom] [Etale H.X.hom]
      (ρ : SchemeAction H T) (hπ : ρ.IsInvariant π)
      (W : Type v) [Group W] (D : Type w) [Group D] (φ : D →* MulAut W)
      (P : Over X.left) [IsFinite P.hom] [Etale P.hom] [Surjective P.hom]
      (F : DeckSections P H φ) (a : Parameter X C A) (x : Over.mk (𝟙 _) ⟶ X),
      letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
      let c := pointedParameter X rs a π x
      let u := regularParameter X rs a
      let y := (splitCameralCover X P π c).hom ≫ projection X (pointedSpace X rs a π x)
      let t := forgetToRegular X rs a π (fixedMark X x A)
      ∃ h : (splitCameralCover X P π c).left ⟶ (cameralCover X π u).left,
        IsPointedSplitProjection X a π rs P x h ∧ Etale h ∧
        ∀ (N : Scheme.{u}) (p : N ⟶ (regularBase X rs a).left)
          (M : CameralNormalization X u ρ π hπ p),
          let g := (pointedNormalization X rs a π (fixedMark X x A) p).hom
          IsReducedCurveFamily (pullback.snd y g) ∧
          ∃ (E : EquivariantNormalizationFamily (splitParameterAction X c π F ρ hπ) g)
            (l : E.family.Z ⟶ M.family.Z),
            IsPullback E.family.toFamily l h M.family.toFamily ∧
              l ≫ M.family.proj = E.family.proj ≫ pullback.fst p t

end Langlands.Ngo.Hitchin
