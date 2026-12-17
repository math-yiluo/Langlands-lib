import Langlands.Ngo.Hitchin.SplitCameralPair

/-! # Monodromy and inertia on the pointed normalization strata -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry Langlands.Topology

universe u v w

namespace Langlands.Ngo.Hitchin

/-- The inertia and stabilizer labels of the pointed scheme are computed on
individual normalized split cameral curves over all geometric parameters.
The order on the strata runs from special to general. -/
structure IsPointedMonodromy {B : Scheme.{u}} (X : Over B) {A : Over B} {T C : Over X.left}
    (rs : C.left.Opens) (a : Parameter X C A) (π : T ⟶ C) (x : Over.mk (𝟙 B) ⟶ X)
    {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}
    {P : Over X.left} {H : GroupScheme X.left} (F : DeckSections P H φ)
    (ρ : SchemeAction H T) (hπ : ρ.IsInvariant π) (r : B ⟶ P.left)
    (R : FrontierStratification (pointedSpace X rs a π x).left)
    (L : R.Index → Subgroup (SemidirectProduct W D φ) × Subgroup (SemidirectProduct W D φ)) : Prop where
  geometric : ∀ (K : Type u) [Field K] [IsAlgClosed K] (uK : Spec (CommRingCat.of K) ⟶ B)
    (z : Over.mk uK ⟶ pointedSpace X rs a π x),
    IsSplitCameralPair X π F ρ hπ ((Over.pullback X.hom).map z ≫ pointedParameter X rs a π x)
      (z.left ≫ pointedToralLift X rs a π x) (uK ≫ r)
      (L (R.label (z.left (IsLocalRing.closedPoint K))))
  inertia_le : ∀ i, (L i).1 ≤ (L i).2
  normal : ∀ i, ((L i).1.subgroupOf (L i).2).Normal
  weyl : ∀ i, (L i).1 ≤ (SemidirectProduct.rightHom : SemidirectProduct W D φ →* D).ker
  monotone : Monotone L
  closed_le : ∀ Q, IsClosed {z | L (R.label z) ≤ Q}
  locallyClosed_eq : ∀ Q, IsLocallyClosed {z | L (R.label z) = Q}

/-- Ngô §§5.4.2–6. Every radicial stratification of the pointed base change
of a universal normalization carries a unique such labelling. -/
def PointedMonodromyStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom],
    StacksIsProjective X.hom →
    ∀ (A : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]
      (T C : Over X.left) (π : T ⟶ C) [IsFinite π.left] [Flat π.left] [Surjective π.left]
      (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
      (H : GroupScheme X.left) [IsFinite H.X.hom] [Etale H.X.hom]
      (ρ : SchemeAction H T) (hπ : ρ.IsInvariant π), SimplyTransitiveOver X rs π ρ →
    ∀ (W : Type v) [Group W] [Finite W] (D : Type w) [Group D] [Finite D]
      (φ : D →* MulAut W) (P : Over X.left) [IsFinite P.hom] [Etale P.hom] [Surjective P.hom]
      (F : DeckSections P H φ), F.IsSplitting → IsUnit (Nat.card W : k) →
    ∀ (a : Parameter X C A) (x : Over.mk (𝟙 _) ⟶ X)
      (r : Spec (CommRingCat.of k) ⟶ P.left), r ≫ P.hom = x.left →
      letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
      ∀ (N : Scheme.{u}) (p : N ⟶ (regularBase X rs a).left)
        (M : CameralNormalization X (regularParameter X rs a) ρ π hπ p), M.IsUniversal →
        ∀ R : RadicialStratification (pointedNormalization X rs a π (fixedMark X x A) p).hom,
          ∃! L, IsPointedMonodromy X rs a π x F ρ hπ r R.strata L

end Langlands.Ngo.Hitchin
