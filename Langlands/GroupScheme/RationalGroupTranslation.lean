import Langlands.AbelianScheme.GroupScheme
import Langlands.AlgebraicGeometry.PointedConnectedComponentGeometry
import Langlands.AlgebraicGeometry.RationalMapDivisorExtension
import Langlands.AlgebraicGeometry.SmoothNormalDomainStalks
import WeilConjectures.Compactification.Dense

/-! # Rational translation on a compactification of a group -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.MonObj

noncomputable section

namespace Langlands.GroupScheme

open Langlands.AlgebraicGeometry

variable {k : Type u} [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
  (c : Compactification G.X.hom)

local notation "Y" => (pullback G.X.hom c.g : Scheme)
local notation "π" => pullback.snd G.X.hom c.g
local notation "q" => pullback.fst G.X.hom c.g

private instance : IsOpenImmersion c.i := c.isOpenImmersion
private instance : IsProper c.g := c.isProper

private instance : c.Z.IsSeparated := ⟨by
  rw [← terminal.comp_from c.g]
  infer_instance⟩

private theorem product_geometricallyConnected [ConnectedSpace G.X.left] :
    GeometricallyConnected π := by
  let e : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X := 1
  have : GeometricallyConnected G.X.hom :=
    geometricallyConnected_of_connected_section _ e.left (Over.w e)
  infer_instance

/-- The product of the group and the integral compactification is integral. -/
theorem compactificationTranslationSource_integral [ConnectedSpace G.X.left] [Smooth G.X.hom]
    [IsIntegral c.Z] :
    IsIntegral Y := by
  have := product_geometricallyConnected G c
  exact isIntegral_of_smooth_geometricallyConnected π

private def groupOpen : (Y).Opens := π ⁻¹ᵁ c.i.opensRange

private def openCoordinate : (groupOpen G c).toScheme ⟶ G.X.left :=
  IsOpenImmersion.lift c.i ((groupOpen G c).ι ≫ π) (by
    rintro _ ⟨x, rfl⟩
    exact x.property)

private theorem openCoordinate_comp :
    openCoordinate G c ≫ c.i = (groupOpen G c).ι ≫ π :=
  IsOpenImmersion.lift_fac c.i _ _

private def openOver : Over (Spec (CommRingCat.of k)) :=
  Over.mk ((groupOpen G c).ι ≫ π ≫ c.g)

private def openLeft : openOver G c ⟶ G.X :=
  Over.homMk ((groupOpen G c).ι ≫ q) (by
    change ((groupOpen G c).ι ≫ q) ≫ G.X.hom = (groupOpen G c).ι ≫ π ≫ c.g
    rw [Category.assoc, pullback.condition])

private def openRight : openOver G c ⟶ G.X :=
  Over.homMk (openCoordinate G c) (by
    change openCoordinate G c ≫ G.X.hom = (groupOpen G c).ι ≫ π ≫ c.g
    calc
      _ = openCoordinate G c ≫ c.i ≫ c.g := congrArg (openCoordinate G c ≫ ·) c.comm
      _ = _ := by rw [← Category.assoc, openCoordinate_comp, Category.assoc])

private theorem groupOpen_dense [IsIntegral Y] : Dense (groupOpen G c : Set ↥Y) := by
  apply (groupOpen G c).isOpen.dense
  let e : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X := 1
  let x := e.left (IsLocalRing.closedPoint k)
  let a := pullback.lift (𝟙 G.X.left) c.i (by simpa using c.comm)
  refine ⟨a x, ?_⟩
  change (a ≫ π) x ∈ c.i.opensRange
  rw [pullback.lift_snd]
  exact ⟨x, rfl⟩

/-- Translation on the dense product with the original group open. -/
def compactificationTranslation [IsIntegral Y] : (Y).PartialMap c.Z where
  domain := groupOpen G c
  dense_domain := groupOpen_dense G c
  hom := (openLeft G c * openRight G c).left ≫ c.i

theorem compactificationTranslation_over [IsIntegral Y] :
    (compactificationTranslation G c).hom ≫ c.g =
      (compactificationTranslation G c).domain.ι ≫ π ≫ c.g := by
  change ((openLeft G c * openRight G c).left ≫ c.i) ≫ c.g =
    (groupOpen G c).ι ≫ π ≫ c.g
  rw [Category.assoc, ← c.comm]
  exact Over.w (openLeft G c * openRight G c)

/-- The same translation on its maximal domain of definition. -/
def maximalCompactificationTranslation [IsIntegral Y] : (Y).PartialMap c.Z :=
  (compactificationTranslation G c).toRationalMap.toPartialMap

private theorem maximalTranslation_restrict [IsIntegral Y] :
    (Y).homOfLE (compactificationTranslation G c).le_domain_toRationalMap ≫
      (maximalCompactificationTranslation G c).hom = (compactificationTranslation G c).hom :=
  (compactificationTranslation G c).toPartialMap_toRationalMap_restrict

set_option backward.isDefEq.respectTransparency false in
private theorem maximalTranslation_over [IsIntegral Y] :
    (maximalCompactificationTranslation G c).hom ≫ c.g =
      (maximalCompactificationTranslation G c).domain.ι ≫ π ≫ c.g := by
  let r := compactificationTranslation G c
  let t := maximalCompactificationTranslation G c
  let j := (Y).homOfLE r.le_domain_toRationalMap
  have hj : j ≫ t.hom = r.hom := maximalTranslation_restrict G c
  have hjι : j ≫ t.domain.ι = r.domain.ι := Scheme.homOfLE_ι _ _
  have : IsDominant j := Opens.isDominant_homOfLE r.dense_domain r.le_domain_toRationalMap
  change t.hom ≫ c.g = t.domain.ι ≫ π ≫ c.g
  apply AlgebraicGeometry.ext_of_isDominant j
  calc
    j ≫ t.hom ≫ c.g = r.hom ≫ c.g := by rw [← Category.assoc, hj]
    _ = r.domain.ι ≫ π ≫ c.g := compactificationTranslation_over G c
    _ = j ≫ t.domain.ι ≫ π ≫ c.g := by rw [← hjι, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Translation is dominant if the original group is dense in the compactification. -/
theorem compactificationTranslation_dominant [IsIntegral Y] [IsDominant c.i] :
    IsDominant (compactificationTranslation G c).hom := by
  let e : G.X ⟶ G.X := 1
  let a : G.X.left ⟶ Y := pullback.lift e.left c.i (by rw [Over.w e, ← c.comm])
  have haπ : a ≫ π = c.i := pullback.lift_snd _ _ _
  have haq : a ≫ q = e.left := pullback.lift_fst _ _ _
  let b := IsOpenImmersion.lift (groupOpen G c).ι a (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change (a ≫ π) x ∈ c.i.opensRange
    rw [haπ]
    exact ⟨x, rfl⟩)
  have hb : b ≫ (groupOpen G c).ι = a := IsOpenImmersion.lift_fac _ _ _
  let d : G.X ⟶ openOver G c := Over.homMk b (by
    change b ≫ (groupOpen G c).ι ≫ π ≫ c.g = G.X.hom
    rw [← Category.assoc, hb, ← Category.assoc, haπ, ← c.comm])
  have h₁ : d ≫ openLeft G c = e := Over.OverMorphism.ext (by
    change b ≫ (groupOpen G c).ι ≫ q = e.left
    rw [← Category.assoc, hb, haq])
  have h₂ : d ≫ openRight G c = 𝟙 G.X := Over.OverMorphism.ext (by
    apply (cancel_mono c.i).mp
    change (b ≫ openCoordinate G c) ≫ c.i = c.i
    rw [Category.assoc, openCoordinate_comp, ← Category.assoc, hb, haπ])
  have he : d ≫ (openLeft G c * openRight G c) = 𝟙 G.X := by
    rw [MonObj.comp_mul, h₁, h₂]
    exact one_mul _
  have hcomp : b ≫ (compactificationTranslation G c).hom = c.i := by
    change b ≫ (openLeft G c * openRight G c).left ≫ c.i = c.i
    simpa only [Category.assoc, Over.comp_left, Over.id_left, Category.id_comp,
      d, Over.homMk_left] using
      congrArg (fun f : G.X ⟶ G.X => f.left ≫ c.i) he
  have : IsDominant (b ≫ (compactificationTranslation G c).hom) := by
    rw [hcomp]
    infer_instance
  exact IsDominant.of_comp b _

/-- The morphism on the maximal domain remains dominant. -/
theorem maximalCompactificationTranslation_dominant [IsIntegral Y] [IsDominant c.i] :
    IsDominant (maximalCompactificationTranslation G c).hom := by
  let r := compactificationTranslation G c
  let t := maximalCompactificationTranslation G c
  let j := (Y).homOfLE r.le_domain_toRationalMap
  have h : j ≫ t.hom = r.hom := maximalTranslation_restrict G c
  have : IsDominant (j ≫ t.hom) := h.symm ▸ compactificationTranslation_dominant G c
  exact IsDominant.of_comp j t.hom

set_option backward.isDefEq.respectTransparency false in
/-- At a point where translation is defined, its value lies in the original group
exactly when the second coordinate lies in that group. -/
theorem compactificationTranslation_preserves_boundary [IsIntegral Y]
    (x : (maximalCompactificationTranslation G c).domain) :
    (maximalCompactificationTranslation G c).hom x ∈ c.i.opensRange ↔
      π x.val ∈ c.i.opensRange := by
  let r := compactificationTranslation G c
  let t := maximalCompactificationTranslation G c
  let j := (Y).homOfLE r.le_domain_toRationalMap
  have hj : j ≫ t.hom = r.hom := maximalTranslation_restrict G c
  have hjι : j ≫ t.domain.ι = r.domain.ι := Scheme.homOfLE_ι _ _
  constructor
  · intro hx
    let W := t.hom ⁻¹ᵁ c.i.opensRange
    let b := W.ι ≫ t.domain.ι
    let right := IsOpenImmersion.lift c.i (W.ι ≫ t.hom) (by
      rintro _ ⟨w, rfl⟩
      exact w.property)
    have hright : right ≫ c.i = W.ι ≫ t.hom := IsOpenImmersion.lift_fac c.i _ _
    let T := Over.mk (b ≫ π ≫ c.g)
    let g : T ⟶ G.X := Over.homMk (b ≫ q) (by
      change (b ≫ q) ≫ G.X.hom = b ≫ π ≫ c.g
      rw [Category.assoc, pullback.condition])
    let h : T ⟶ G.X := Over.homMk right (by
      change right ≫ G.X.hom = b ≫ π ≫ c.g
      calc
        _ = right ≫ c.i ≫ c.g := congrArg (right ≫ ·) c.comm
        _ = b ≫ π ≫ c.g := by
          rw [← Category.assoc, hright, Category.assoc, maximalTranslation_over]
          exact (Category.assoc _ _ _).symm)
    let V := b ⁻¹ᵁ r.domain
    let v := IsOpenImmersion.lift r.domain.ι (V.ι ≫ b) (by
      rintro _ ⟨w, rfl⟩
      exact ⟨⟨b w.val, w.property⟩, rfl⟩)
    have hv : v ≫ r.domain.ι = V.ι ≫ b := IsOpenImmersion.lift_fac _ _ _
    have hvj : v ≫ j = V.ι ≫ W.ι := by
      apply (cancel_mono t.domain.ι).mp
      rw [Category.assoc, Category.assoc, hjι]
      exact hv
    let T₀ := Over.mk (V.ι ≫ T.hom)
    let a : T₀ ⟶ T := Over.homMk V.ι
    let a₀ : T₀ ⟶ openOver G c := Over.homMk v (by
      change v ≫ r.domain.ι ≫ π ≫ c.g = V.ι ≫ b ≫ π ≫ c.g
      rw [← Category.assoc, hv, Category.assoc])
    have hg : a ≫ g = a₀ ≫ openLeft G c := by
      apply Over.OverMorphism.ext
      change V.ι ≫ b ≫ q = v ≫ r.domain.ι ≫ q
      simpa only [Category.assoc] using congrArg (· ≫ q) hv.symm
    have hh : a ≫ h = a₀ ≫ (openLeft G c * openRight G c) := by
      apply Over.OverMorphism.ext
      apply (cancel_mono c.i).mp
      change (V.ι ≫ right) ≫ c.i = (v ≫ (openLeft G c * openRight G c).left) ≫ c.i
      rw [Category.assoc, hright, Category.assoc]
      change (V.ι ≫ W.ι) ≫ t.hom = v ≫ r.hom
      rw [← hvj, Category.assoc, hj]
    have : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion (W.ι ≫ t.domain.ι))
    have : IsDominant V.ι := Opens.isDominant_ι (r.dense_domain.preimage b.isOpenMap)
    have hback : (g⁻¹ * h).left ≫ c.i = b ≫ π := by
      apply AlgebraicGeometry.ext_of_isDominant V.ι
      have he : a ≫ (g⁻¹ * h) = a₀ ≫ openRight G c := by
        rw [MonObj.comp_mul, GrpObj.comp_inv, hg, hh, MonObj.comp_mul, inv_mul_cancel_left]
      have he' := congrArg (fun f : T₀ ⟶ G.X => f.left ≫ c.i) he
      change (V.ι ≫ (g⁻¹ * h).left) ≫ c.i = (v ≫ openCoordinate G c) ≫ c.i at he'
      rw [Category.assoc, Category.assoc, openCoordinate_comp] at he'
      change V.ι ≫ (g⁻¹ * h).left ≫ c.i = v ≫ r.domain.ι ≫ π at he'
      rw [← Category.assoc v r.domain.ι π, hv, Category.assoc] at he'
      exact he'
    let xW : W := ⟨x, hx⟩
    refine ⟨(g⁻¹ * h).left xW, ?_⟩
    exact congrArg (fun f : W.toScheme ⟶ c.Z => f xW) hback
  · intro hx
    let x₀ : r.domain := ⟨x.val, hx⟩
    have he := congrArg (fun f : r.domain.toScheme ⟶ c.Z => f x₀) hj
    have hpoint : j x₀ = x := by
      apply Subtype.ext
      have he' := congrArg (fun f : r.domain.toScheme ⟶ Y => f x₀) hjι
      rw [Scheme.Hom.comp_apply] at he'
      exact he'
    rw [Scheme.Hom.comp_apply, hpoint] at he
    have hmem : r.hom x₀ ∈ c.i.opensRange := ⟨(openLeft G c * openRight G c).left x₀, rfl⟩
    exact (congrArg (fun y : c.Z => y ∈ c.i.opensRange) he).mpr hmem

private theorem isField_asFiber_of_isField {X S : Scheme.{u}} (f : X ⟶ S)
    (y : S) (z : f.fiber y) (h : IsField ((f.fiber y).presheaf.stalk z)) :
    IsField ((f.fiber (f (f.fiberι y z))).presheaf.stalk (f.asFiber (f.fiberι y z))) := by
  generalize hx : f.fiberι y z = x
  have hxy : f x = y := hx ▸ (f.fiberHomeo y z).property
  subst y
  have he : z = f.asFiber x :=
    (f.fiberι (f x)).isEmbedding.injective (hx.trans (f.fiberι_asFiber x).symm)
  exact he ▸ h

/-- Translation is defined at the generic point of the fibre over any
height-one point of the normal compactification. -/
theorem compactificationTranslation_defined_over_height_one
    [ConnectedSpace G.X.left] [Smooth G.X.hom] [IsIntegral c.Z] [IsIntegral Y] (y : c.Z)
    (hn : IsIntegrallyClosed (c.Z.presheaf.stalk y))
    (hd : ringKrullDim (c.Z.presheaf.stalk y) = 1) :
    ∃ x : ↥Y, π x = y ∧ IsDiscreteValuationRing ((Y).presheaf.stalk x) ∧
      x ∈ (compactificationTranslation G c).toRationalMap.domain := by
  have := product_geometricallyConnected G c
  have : GeometricallyIntegral π := geometricallyIntegral_of_smooth_geometricallyConnected π
  have : IsIntegral ((π).fiber y) := inferInstance
  have : IsLocallyNoetherian c.Z := LocallyOfFiniteType.isLocallyNoetherian c.g
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
  let z := genericPoint ((π).fiber y)
  let x := (π).fiberι y z
  have hxy : π x = y := ((π).fiberHomeo y z).property
  have hv : IsDiscreteValuationRing (c.Z.presheaf.stalk (π x)) := by
    rw [hxy]
    exact isDiscreteValuationRing_stalk_of_normal_height_one y hn hd
  have hf := isField_asFiber_of_isField π y z
    ((inferInstance : Field ((π).fiber y).functionField).toIsField)
  have : IsDiscreteValuationRing ((Y).presheaf.stalk x) :=
    isDiscreteValuationRing_stalk_of_flat_fibre_field π x hv hf
  refine ⟨x, hxy, ‹_›, ?_⟩
  exact rationalMap_mem_domain_of_proper_of_valuationRing (π ≫ c.g) c.g
    (compactificationTranslation G c) (compactificationTranslation_over G c) x inferInstance

end Langlands.GroupScheme
