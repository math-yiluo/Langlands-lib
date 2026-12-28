import Langlands.Representation.Aubert.General.Parabolic
import Langlands.Representation.Mirabolic.MixedProducts

/-! # Normalized Jacquet restriction in one tensor coordinate -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Aubert.General HaarModulus MixedProductTensor
universe g h u r

/-- The first coordinate stays unchanged and the second Levi coordinate is read via `f`. -/
def StarProductJacquet.coordinates {G : Type g} [Group G] [TopologicalSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] {T : Type u} [Group T] [TopologicalSpace T]
    (p : G →* T × H) {A : Subgroup G} {M : Subgroup H} (f : A →* M) : A →* T × M :=
  ((MonoidHom.fst _ _).comp (p.comp A.subtype)).prod f

/-- When a radical maps isomorphically onto the radical in the second factor,
Jacquet restriction preserves the first factor, including the normalization. -/
def StarProductJacquetStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] {T : Type u} [Group T] [TopologicalSpace T]
    (p : G →* T × H) (hp : Continuous p)
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace H] [NonarchimedeanGroup H]
    (N A : Subgroup G) (U M : Subgroup H) (hc : IsClosed (N : Set G))
    (hn : A ≤ Subgroup.normalizer (N : Set G)) (hu : IsClosed (U : Set H))
    (hm : M ≤ Subgroup.normalizer (U : Set H)) (e : N ≃ₜ* U) (f : A →* M),
    (∀ x : N, p x.val = (1,(e x).val)) → (∀ a : A, (p a.val).2 = (f a).val) →
    ∀ (Y : SmoothRep.{0,u,r} ℂ T) (Q : SmoothRep.{0,h,r} ℂ H),
      let Z := pullbackObj p hp (externalObj (Y,Q))
      let J := (normalizedJacquetFunctor N A hc hn).obj Z
      let J' := (normalizedJacquetFunctor U M hu hm).obj Q
      Nonempty (J.representation.Equiv
        ((external Y.representation J'.representation).comp (StarProductJacquet.coordinates p f)))

end Langlands.Endoscopy.CoTempered
