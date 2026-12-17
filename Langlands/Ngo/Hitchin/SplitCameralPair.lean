import Langlands.Ngo.Hitchin.PointedSplitNormalization
import Langlands.Ngo.Hitchin.NormalizedAction

/-! # The marked pair on an individual split cameral curve -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry

universe u v w

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} (X : Over B) {T C : Over X.left} (π : T ⟶ C)
  {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}
  {P : Over X.left} {H : GroupScheme X.left} (F : DeckSections P H φ)
  (ρ : SchemeAction H T) (hπ : ρ.IsInvariant π)
  {K : Type u} [Field K] {uK : Spec (CommRingCat.of K) ⟶ B}
  (a : Parameter X C (Over.mk uK)) (t : Spec (CommRingCat.of K) ⟶ T.left)
  (r : Spec (CommRingCat.of K) ⟶ P.left)
  (L : Subgroup (SemidirectProduct W D φ) × Subgroup (SemidirectProduct W D φ))

/-- A pair computed on the normalized split cameral curve with prescribed
toral and splitting coordinates. This includes existence of a normalization,
uniqueness of the mark on every normalization and realization by a lifted action. -/
def IsSplitCameralPair : Prop :=
  let Y := splitCameralCover X P π a
  let τ := splitCameralAction X a π F ρ hπ
  IsNoetherian Y.left ∧ IsReduced Y.left ∧
  (∃ (Z : Scheme.{u}) (ν : Z ⟶ Y.left), IsCurveNormalization ν) ∧
  ∀ (Z : Scheme.{u}) (ν : Z ⟶ Y.left), IsCurveNormalization ν →
    let marked := fun b : Spec (CommRingCat.of K) ⟶ Z =>
      IsSplitMark X a π (𝟙 _) t r (b ≫ ν)
    (∃! b, marked b) ∧
    ∀ b, marked b →
      ∃ σ : SemidirectProduct W D φ →* Aut (Over.mk (ν ≫ Y.hom)),
        (∀ g, (σ g).asIso.hom.left ≫ ν = ν ≫ (τ g).asIso.hom.left) ∧
        let m := b (IsLocalRing.closedPoint K)
        (componentInertia (underlyingAction σ) m, componentStabilizer (underlyingAction σ) m) = L

/-- The pair can be read with the Chapter 4 action on any normalization. -/
theorem IsSplitCameralPair.normalized_eq
    (h : IsSplitCameralPair X π F ρ hπ a t r L)
    [IsNoetherian (splitCameralCover X P π a).left] [IsReduced (splitCameralCover X P π a).left]
    {Z : Scheme.{u}} (ν : Z ⟶ (splitCameralCover X P π a).left) (hν : IsCurveNormalization ν)
    (b : Spec (CommRingCat.of K) ⟶ Z) (hb : IsSplitMark X a π (𝟙 _) t r (b ≫ ν))
    (hn : NormalizationActionStatement.{u,max v w}) :
    normalizedMonodromyPair ν hν (splitCameralAction X a π F ρ hπ) hn
      (b (IsLocalRing.closedPoint K)) = L := by
  obtain ⟨σ, hσ, hL⟩ := (h.2.2.2 Z ν hν).2 b hb
  rw [normalizedAction_unique ν hν (splitCameralAction X a π F ρ hπ) hn σ hσ] at hL
  exact hL

/-- For a marked section of an equivariant simultaneous normalization,
compute the fibre pair using the split cameral curve of the restricted
characteristic, at any geometric parameter where the mark is regular. -/
def SplitCameralPairStatement : Prop :=
  ∀ (B : Scheme.{u}) (X S : Over B) [SmoothOfRelativeDimension 1 X.hom]
    (T C : Over X.left) (π : T ⟶ C) (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
    (H : GroupScheme X.left) (ρ : SchemeAction H T) (hπ : ρ.IsInvariant π)
    (W : Type v) [Group W] (D : Type w) [Group D] (φ : D →* MulAut W)
    (P : Over X.left) [Etale P.hom] (F : DeckSections P H φ) (a : Parameter X C S)
    (N : Scheme.{u}) (g : N ⟶ S.left),
    let y := (splitCameralCover X P π a).hom ≫ projection X S
    IsReducedCurveFamily (pullback.snd y g) →
    ∀ (E : EquivariantNormalizationFamily (splitParameterAction X a π F ρ hπ) g)
      (b : N ⟶ E.family.Z) (hb : b ≫ E.family.proj = 𝟙 N)
      (K : Type u) [Field K] [IsAlgClosed K] (uK : Spec (CommRingCat.of K) ⟶ B)
      (s : Spec (CommRingCat.of K) ⟶ N) (z : Over.mk uK ⟶ S), s ≫ g = z.left →
    ∀ (t : Spec (CommRingCat.of K) ⟶ T.left) (r : Spec (CommRingCat.of K) ⟶ P.left),
      Set.range (t ≫ π.left) ⊆ (rs : Set C.left) →
      IsSplitMark X a π z.left t r (s ≫ b ≫ E.family.toFamily) →
      IsSplitCameralPair X π F ρ hπ ((Over.pullback X.hom).map z ≫ a) t r
        (fiberMonodromyPair E.family.proj E.action b hb s)

end Langlands.Ngo.Hitchin
