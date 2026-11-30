import Langlands.AbelianScheme.TranslationExtension.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! # Points of schemes over a discrete valuation ring that are generic in their fibre -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

namespace Langlands.AbelianScheme.TranslationExtension

open Langlands.AlgebraicGeometry

section Topology

variable {X S : Scheme.{u}}

/-- The generic points of the fibres have no proper generization in their fibre. -/
theorem eq_of_mem_fibreGenericPoints {p : X ⟶ S} {x : X} (hx : x ∈ fibreGenericPoints p)
    {y : X} (hy : p y = p x) (hyx : y ⤳ x) : y = x := by
  obtain ⟨s, g, hg, rfl⟩ := Set.mem_iUnion.mp hx
  have hps : p (p.fiberι s g) = s := (p.fiberHomeo s g).2
  let w := (p.fiberHomeo s).symm ⟨y, hy.trans hps⟩
  have hw : p.fiberι s w = y := p.fiberι_fiberHomeo_symm s _
  have hwz : w ⤳ g := (p.fiberι s).isEmbedding.specializes_iff.mp (hw ▸ hyx)
  have hEq : w = g := GenericPointAvoidance.mem_genericPoints_iff.mp hg _ hwz
  rw [← hw, hEq]

end Topology

section DVR

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {T : Scheme.{u}} (p : T ⟶ Spec (CommRingCat.of R))

/-- A point is good for `p : T ⟶ Spec R` if it lies over the generic point, or lies over the
closed point and has no proper generization in the closed fibre. -/
def IsGood (x : T) : Prop :=
  p.base x ≠ IsLocalRing.closedPoint R ∨ ∀ y, p.base y = p.base x → y ⤳ x → y = x

variable {p}

/-- Every point has a good generization in its fibre. -/
theorem exists_isGood_specializes (x : T) : ∃ y, IsGood p y ∧ p.base y = p.base x ∧ y ⤳ x := by
  obtain ⟨y, hy, hpy, hyx⟩ := exists_fibreGenericPoint_specializes p x
  exact ⟨y, Or.inr fun z hz hzy => eq_of_mem_fibreGenericPoints hy hz hzy, hpy, hyx⟩

/-- An open subset containing every good point is dense in every fibre. -/
theorem fibreGenerizationDense_of_isGood {U : Set T} (hU : ∀ x, IsGood p x → x ∈ U) :
    FibreGenerizationDense p U := by
  intro x
  obtain ⟨y, hy, hpy, hyx⟩ := exists_isGood_specializes (p := p) x
  exact ⟨y, hU y hy, hpy, hyx⟩

/-- An open subset of `T` containing the generic fibre and meeting every irreducible component
of the closed fibre contains every good point. -/
theorem isGood_mem_of_components (V : T.Opens)
    (hVη : ∀ x : T, p.base x ≠ IsLocalRing.closedPoint R → x ∈ V)
    (hVs : ∀ C ∈ irreducibleComponents {x : T // p.base x = IsLocalRing.closedPoint R},
      ∃ x ∈ C, x.1 ∈ V) {x : T} (hx : IsGood p x) : x ∈ V := by
  rcases hx with hx | hx
  · exact hVη x hx
  by_cases hxc : p.base x = IsLocalRing.closedPoint R
  swap
  · exact hVη x hxc
  let x' : {x : T // p.base x = IsLocalRing.closedPoint R} := ⟨x, hxc⟩
  obtain ⟨y, hyC, hyV⟩ := hVs (irreducibleComponent x')
    (irreducibleComponent_mem_irreducibleComponents x')
  have hirr : IsIrreducible (Subtype.val '' irreducibleComponent x') :=
    (isIrreducible_irreducibleComponent).image _ continuous_subtype_val.continuousOn
  have hcl := hirr.closure
  let c := hcl.genericPoint
  have hc : IsGenericPoint c (closure (Subtype.val '' irreducibleComponent x')) :=
    hcl.isGenericPoint_genericPoint isClosed_closure
  have hclosed : IsClosed {x : T | p.base x = IsLocalRing.closedPoint R} :=
    (IsLocalRing.isClosed_singleton_closedPoint R).preimage p.base.hom.continuous
  have hcmem : p.base c = IsLocalRing.closedPoint R := by
    have : closure (Subtype.val '' irreducibleComponent x') ⊆
        {x : T | p.base x = IsLocalRing.closedPoint R} :=
      closure_minimal (by rintro _ ⟨z, -, rfl⟩; exact z.2) hclosed
    exact this hc.mem
  have hcx : c ⤳ x := hc.specializes
    (subset_closure ⟨x', mem_irreducibleComponent, rfl⟩)
  have hceq : c = x := hx c (hcmem.trans hxc.symm) hcx
  have hxy : x ⤳ y.1 := by
    rw [← hceq]
    exact hc.specializes (subset_closure ⟨y, hyC, rfl⟩)
  exact hxy.mem_open V.2 hyV

/-- A good point of an open subscheme is a good point of the ambient scheme. -/
theorem isGood_of_isGood_ι (V : T.Opens) {x : V.toScheme} (hx : IsGood (V.ι ≫ p) x) :
    IsGood p (V.ι x) := by
  rcases hx with hx | hx
  · exact Or.inl hx
  · refine Or.inr fun y hy hyx => ?_
    have hyV : y ∈ V := hyx.mem_open V.2 (by rw [← Scheme.Opens.range_ι V]; exact Set.mem_range_self x)
    obtain ⟨y', rfl⟩ : ∃ y' : V.toScheme, V.ι y' = y := ⟨⟨y, hyV⟩, rfl⟩
    have := hx y' hy (V.ι.isOpenEmbedding.toIsInducing.specializes_iff.mp hyx)
    rw [this]

/-- A good point of the ambient scheme lying in an open subscheme is good there. -/
theorem isGood_ι_of_isGood (V : T.Opens) {x : V.toScheme} (hx : IsGood p (V.ι x)) :
    IsGood (V.ι ≫ p) x := by
  rcases hx with hx | hx
  · exact Or.inl hx
  · refine Or.inr fun y hy hyx => ?_
    exact V.ι.isOpenEmbedding.injective (hx _ hy (hyx.map V.ι.base.hom.continuous))

/-- A flat morphism over `Spec R` maps good points to good points. -/
theorem isGood_map_of_flat {T' : Scheme.{u}} {p' : T' ⟶ Spec (CommRingCat.of R)}
    (φ : T' ⟶ T) [Flat φ] (hφ : φ ≫ p = p') {x : T'} (hx : IsGood p' x) :
    IsGood p (φ x) := by
  have hφx : ∀ z, p.base (φ z) = p'.base z := fun z => by
    rw [← hφ]; rfl
  rcases hx with hx | hx
  · exact Or.inl (by rwa [hφx])
  · refine Or.inr fun y hy hyx => ?_
    obtain ⟨z, hzx, rfl⟩ := Flat.generalizingMap φ hyx
    rw [hx z (by rw [← hφx, ← hφx, hy]) hzx]

end DVR

end Langlands.AbelianScheme.TranslationExtension
