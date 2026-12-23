import Langlands.Ngo.Hitchin.CameralDiscFixed
import Langlands.Ngo.Hitchin.FramedDiscSum
import Langlands.Ngo.Hitchin.Jet

/-! # The normalized split cameral cover over a formal disc

Over a formal disc of the curve family carrying a Weyl equivariant cartesian model of the
cameral cover by the cameral algebra of an arc, the pulled back normalization of the split
cameral cover is induced from the normalized cameral algebra along the Weyl group. This file
states the proposition and does not prove it. -/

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

/-- Over a formal disc `d` of the curve family, let `y` present the cameral cover over the disc
by the cameral algebra of an arc `γ`, Weyl equivariantly for the coordinates given by a lift
`f₀` of the disc to the splitting cover. Then some map `f` from the normalized cameral algebra
to the normalization lies over `y` and `f₀`, is Weyl equivariant, and its translates by
coset representatives of the Weyl group present the pulled back normalization as a disjoint
union. -/
def DiscNormalizationStatement : Prop :=
  ∀ {k₀ : Type u} [Field k₀] {X : Over (Spec (.of k₀))} {T C P : Over X.left}
    {H : GroupScheme X.left} {D : Type w} [Group D] {Λ : Type e} [Finite Λ] {M N : Type u} [AddCommGroup M]
    [AddCommGroup N] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N]
    [Module.Finite ℤ N] {R : RootDatum Λ M N} [R.IsReduced] (β : R.Base) {δ : D →* R.Aut}
    {π : T ⟶ C} {F : DeckSections P H (weylAction δ)} {α : SchemeAction H T}
    {hπ : α.IsInvariant π} {k : Type u} [Field k] [IsAlgClosed k], GoodCharacteristic k β →
  ∀ {s : Spec (.of k) ⟶ Spec (.of k₀)} {a : Parameter X C (Over.mk s)} {t : Spec (.of k) ⟶ T.left}
    {r : Spec (.of k) ⟶ P.left}
    {L : Subgroup (SemidirectProduct R.weylGroup D (weylAction δ)) ×
       Subgroup (SemidirectProduct R.weylGroup D (weylAction δ))}
    (A : SplitComponent X π F α hπ a t r L)
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [IsFinite π.left] [IsFinite P.hom]
    [Etale P.hom] [IsNoetherian (splitCameralCover X P π a).left]
    [IsAffineHom (A.ν ≫ (splitCameralCover X P π a).hom)],
    F.IsSplitting →
  ∀ (d : FormalDisc X s) (γ : toralInvariants k R →ₐ[k] PowerSeries k),
    γ (rootDiscriminant k R) ≠ 0 →
  ∀ [Module.Finite (PowerSeries k) (Local.cameralAlgebra γ)],
    let S := Over.mk ((d.map ≫ a.left) ≫ C.hom)
    let p := Spec.map (ofHom (algebraMap (PowerSeries k) (Local.cameralAlgebra γ)))
    let Z := Over.mk (p ≫ S.hom)
    let i : Z ⟶ S := Over.homMk p rfl
    ∀ (f₀ : S ⟶ P) (y : Z ⟶ T), IsPullback y.left p π.left (d.map ≫ a.left) →
    (∀ w : R.weylGroup, Spec.map (ofHom (Local.cameralAction γ w⁻¹).toRingHom) ≫ y.left =
      (α.act (i ≫ f₀ ≫ F.coord w) y).left) →
    ∃ (f : Spec (CommRingCat.of (Local.normalizedCameral γ)) ⟶ A.Z)
      (hf : f ≫ A.ν ≫ (splitCameralCover X P π a).hom =
        Spec.map (ofHom (algebraMap (PowerSeries k) (Local.normalizedCameral γ))) ≫ d.map),
      (∀ w : R.weylGroup, f ≫ (A.τ (SemidirectProduct.inl w)⁻¹).asIso.hom.left =
        Spec.map (ofHom (Local.normalizedAction γ w).toRingHom) ≫ f) ∧
      IsInducedPresentation (A.ν ≫ (splitCameralCover X P π a).hom) d.map A.τ f hf
        SemidirectProduct.inl ∧
      f ≫ A.ν ≫ splitCameralFst X P π a ≫ cameralLift X π a =
        Local.cameralNormalizationMap γ ≫ y.left ∧
      f ≫ A.ν ≫ splitCameralSnd X P π a ≫ pullback.fst P.hom (family X (Over.mk s)).hom =
        Local.cameralNormalizationMap γ ≫ p ≫ f₀.left

end SplitComponent

end Langlands.Ngo.Hitchin
