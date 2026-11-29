import Mathlib.AlgebraicGeometry.Birational.RationalMap

/-! # Rational maps represented on embedded open subschemes -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

variable {U X Y : Scheme.{u}}

/-- A morphism on a dense open immersion viewed as a partial map on the
ambient scheme. -/
def partialMapOfOpenImmersion (i : U ⟶ X) [IsOpenImmersion i] [IsDominant i] (f : U ⟶ Y) :
    X.PartialMap Y :=
  ⟨i.opensRange, i.denseRange, i.isoOpensRange.inv ≫ f⟩

@[reassoc]
theorem partialMapOfOpenImmersion_fac (i : U ⟶ X) [IsOpenImmersion i] [IsDominant i]
    (f : U ⟶ Y) :
    i.isoOpensRange.hom ≫ (partialMapOfOpenImmersion i f).hom = f := by
  change i.isoOpensRange.hom ≫ i.isoOpensRange.inv ≫ f = f
  rw [Iso.hom_inv_id_assoc]

set_option maxHeartbeats 1000000 in
/-- Two partial maps to a separated scheme define the same rational map
if they agree after pullback to a common dominant test. -/
theorem rationalMap_eq_of_common_dominant_test [IsReduced X] [Y.IsSeparated]
    (f g : X.PartialMap Y) (a : U ⟶ f.domain) (b : U ⟶ g.domain)
    (h : a ≫ f.domain.ι = b ≫ g.domain.ι) [IsDominant (a ≫ f.domain.ι)]
    (he : a ≫ f.hom = b ≫ g.hom) :
    f.toRationalMap = g.toRationalMap := by
  let I := f.domain ⊓ g.domain
  let v := IsOpenImmersion.lift I.ι (a ≫ f.domain.ι) (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact ⟨(a x).property, congrArg (fun c : U ⟶ X ↦ c x) h ▸ (b x).property⟩)
  have hv : v ≫ I.ι = a ≫ f.domain.ι := IsOpenImmersion.lift_fac _ _ _
  let il := X.homOfLE (inf_le_left : I ≤ f.domain)
  let ir := X.homOfLE (inf_le_right : I ≤ g.domain)
  have hl : v ≫ il = a := by
    apply (cancel_mono f.domain.ι).mp
    rw [Category.assoc, Scheme.homOfLE_ι, hv]
  have hr : v ≫ ir = b := by
    apply (cancel_mono g.domain.ι).mp
    rw [Category.assoc, Scheme.homOfLE_ι, hv, h]
  have : IsDominant (v ≫ I.ι) := hv.symm ▸ inferInstance
  have : IsDominant v := IsDominant.of_comp_of_isOpenImmersion v I.ι
  apply Scheme.PartialMap.toRationalMap_eq_iff.mpr
  apply (Scheme.PartialMap.equiv_iff_of_isSeparated (S := ⊤_ Scheme) (f := f) (g := g)).mpr
  change il ≫ f.hom = ir ≫ g.hom
  apply AlgebraicGeometry.ext_of_isDominant v
  rw [← Category.assoc, hl, ← Category.assoc, hr, he]

/-- A representative on a dense open immersion factors through the maximal
domain, and the maximal morphism restricts to that representative. -/
theorem exists_lift_maximal_domain_of_open [IsReduced X] [Y.IsSeparated]
    (r : X.RationalMap Y) (i : U ⟶ X) [IsOpenImmersion i] [IsDominant i] (f : U ⟶ Y)
    (h : (partialMapOfOpenImmersion i f).toRationalMap = r) :
    ∃ j : U ⟶ r.domain, j ≫ r.domain.ι = i ∧ j ≫ r.toPartialMap.hom = f := by
  subst r
  let s := partialMapOfOpenImmersion i f
  let j := X.homOfLE s.le_domain_toRationalMap
  have hj : j ≫ s.toRationalMap.toPartialMap.hom = s.hom :=
    s.toPartialMap_toRationalMap_restrict
  refine ⟨i.isoOpensRange.hom ≫ j, ?_, ?_⟩
  · change (i.isoOpensRange.hom ≫ j) ≫ s.toRationalMap.domain.ι = i
    rw [Category.assoc, Scheme.homOfLE_ι]
    exact Scheme.Hom.isoOpensRange_hom_ι i
  · change (i.isoOpensRange.hom ≫ j) ≫ s.toRationalMap.toPartialMap.hom = f
    rw [Category.assoc, hj]
    exact partialMapOfOpenImmersion_fac i f

end Langlands.AlgebraicGeometry
