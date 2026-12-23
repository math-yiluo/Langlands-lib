import Langlands.Ngo.Hitchin.CameralDiscFixed
import Langlands.Ngo.Hitchin.RegularFixedIso

/-! # The normalized split cameral cover is induced from its marked component

Over every power series point of the curve family, the pulled back normalization of the split
cameral cover is the disjoint union of the translates of the pulled back marked component by
coset representatives of its stabilizer. This file states the proposition and does not prove
it. -/

noncomputable section
universe u w e
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme
open CommRingCat (ofHom)

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SplitComponent

attribute [local instance] noeth

/-- Over every power series point `b₀` of the curve family, the pulled back normalization of
the split cameral cover is induced from the pulled back marked component along the
stabilizer `L.2`: translates of the marked component by coset representatives of `L.2`
present it as a disjoint union. Hypotheses as in `SplitComponent.isIso_regular_of_chartMap`,
with the twisted toral map flat. -/
def ComponentPresentationStatement : Prop :=
  ∀ {B : Scheme.{u}} {X : Over B} {T C P : Over X.left} {H : GroupScheme X.left}
    {D : Type w} [Group D] {Λ : Type e} {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    {R : RootDatum Λ M N} {δ : D →* R.Aut}
    {π : T ⟶ C} {F : DeckSections P H (weylAction δ)} {α : SchemeAction H T}
    {hπ : α.IsInvariant π} {k : Type u} [Field k] {s : Spec (.of k) ⟶ B}
    {a : Parameter X C (Over.mk s)} {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
    {L : Subgroup (SemidirectProduct R.weylGroup D (weylAction δ)) ×
       Subgroup (SemidirectProduct R.weylGroup D (weylAction δ))}
    (A : SplitComponent X π F α hπ a t r L) [PerfectField k]
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    [IsFinite π.left] [Flat π.left] [IsFinite P.hom] [Etale P.hom]
    {rs : C.left.Opens} [Etale (π.left ∣_ rs)] [IsNoetherian (splitCameralCover X P π a).left],
    SimplyTransitiveOver X rs π α → F.IsSplitting → Set.range (t ≫ π.left) ⊆ rs →
    ∀ [IsAffineHom A.projection.left] [IsAffineHom (A.ν ≫ (splitCameralCover X P π a).hom)]
      (b₀ : Spec (CommRingCat.of (PowerSeries k)) ⟶ (family X (Over.mk s)).left),
      IsInducedPresentation (A.ν ≫ (splitCameralCover X P π a).hom) b₀ A.τ
        (discComponentMap A b₀) (discComponentMap_comp A b₀) L.2.subtype

end SplitComponent

end Langlands.Ngo.Hitchin
