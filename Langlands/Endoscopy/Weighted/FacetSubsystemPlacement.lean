import Langlands.Endoscopy.Weighted.FacetSubsystemExpansion
import Langlands.Endoscopy.Weighted.FacetRootRestriction
import Langlands.Endoscopy.Weighted.FacetSplitTorusFactor
import Langlands.GroupScheme.Lie.LinearBaseChangeNaturality
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights

/-! # Subgroup coordinates from a placement of the pinned torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GeometricLie
open scoped CategoryTheory.MonObj RationalLie GeometricLie Classical

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
  {j : H ⟶ C.G}

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
attribute [local instance] Facet.affineBaseChange

/-- A pinning on the given subgroup whose torus can be moved onto the chart torus
inside the ambient group. No tangent or root data comparison is required. -/
structure Placement (C : Chart R P) {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] (j : H ⟶ C.G) where
  p : GaloisPinningData F K H
  g : Points K H
  e : C.p.toSplitPinning.torus ≅ p.toSplitPinning.torus
  square : CommGroupScheme.groupHom e.hom ≫ p.toSplitPinning.inclusion ≫
    (((BC).obj H).innerIso (sectionOver K g)).hom ≫ (BC).map j = C.torusIncl

namespace Placement

variable (b : C.Placement j) (h : C.Subsystem S j)

/-- The subgroup inclusion in the two pinned coordinate systems. -/
def pinnedMap : (BC).obj H ⟶ (BC).obj C.G :=
  (((BC).obj H).innerIso (sectionOver K b.g)).hom ≫ (BC).map j ≫
    (((BC).obj C.G).innerIso (sectionOver K C.g)).inv

theorem pinnedMap_square :
    (CommGroupScheme.groupHom b.e.hom ≫ b.p.toSplitPinning.inclusion) ≫ b.pinnedMap =
      C.p.toSplitPinning.inclusion := by
  rw [pinnedMap, Category.assoc, ← Category.assoc _ ((BC).map j),
    ← Category.assoc _ (_ ≫ (BC).map j), ← Category.assoc _ (_ ≫ _ ≫ (BC).map j),
    b.square, torusIncl, Category.assoc, Iso.hom_inv_id, Category.comp_id]

include h in
theorem mono : Mono b.pinnedMap.hom.hom := by
  let : Mono ((BC).map j).hom.hom := (h.closed.baseChange (algebraBaseMap F K)).mono_overHom
  simp only [pinnedMap, Grp.comp_hom_hom]
  infer_instance

omit [Finite k] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Geometric Lie coordinates after conjugating the pinned frame. -/
def move {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] (g : Points K G) :
    Additive (lieKernel ((BC).obj G) K) ≃ₗ[K] Additive (lieKernel G K) :=
  (Lie.targetEquiv (((BC).obj G).innerIso (sectionOver K g)) K).trans
    (Lie.kernelBaseChangeLinearEquiv F K G K)

omit [Finite k] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem move_apply {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (g : Points K G) (X : Additive (lieKernel ((BC).obj G) K)) :
    move g X = adjoint G K g (Lie.kernelBaseChangeLinearEquiv F K G K X) := by
  rw [move, LinearEquiv.trans_apply, Lie.targetEquiv_apply, Lie.targetMapLinear_innerIso,
    Lie.kernelBaseChangeLinearEquiv_adjoint, affineBaseChangeEquiv_constantPoint_sectionOver]

/-- The pinned differential becomes the actual differential after the two frame changes. -/
theorem move_pinnedMap (Y : Additive (lieKernel ((BC).obj H) K)) :
    move C.g (Lie.targetMapLinear b.pinnedMap K Y) = Lie.targetMapLinear j K (move b.g Y) := by
  rw [move, move, LinearEquiv.trans_apply, LinearEquiv.trans_apply, Lie.targetEquiv_apply,
    Lie.targetEquiv_apply, ← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, pinnedMap,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Lie.targetMapLinear_comp, LinearMap.comp_apply, Lie.kernelBaseChangeLinearEquiv_target]

include h in
theorem support (a : R) :
    C.raw a ∈ LinearMap.range (Lie.targetMapLinear b.pinnedMap K) ↔ a.val ∈ S := by
  rw [← h.root_mem_iff a, root, ← move_apply]
  constructor
  · rintro ⟨Y, he⟩
    exact ⟨move b.g Y, (b.move_pinnedMap Y).symm.trans (congrArg (move C.g) he)⟩
  · rintro ⟨Y, he⟩
    obtain ⟨Z, rfl⟩ := (move b.g).surjective Y
    exact ⟨Z, (move C.g).injective ((b.move_pinnedMap Z).trans he)⟩

/-- The subgroup root coordinates are forced by the torus and differential. -/
def coordinates (b : C.Placement j) (h : C.Subsystem S j) : LeviCoordinates b.p.toSplitPinning D S :=
  let : Mono b.pinnedMap.hom.hom := b.mono h
  C.L.ofRootImage b.pinnedMap_square C.mem C.nonzero h.subset (b.support h)

theorem weight (χ : D.X) : (b.coordinates h).weight χ = b.e.inv ≫ C.L.weight χ := rfl

/-- Pull the ambient root vectors back to the subgroup pinning. -/
def raw (b : C.Placement j) (h : C.Subsystem S j) (a : S) : Additive (lieKernel ((BC).obj H) K) :=
  ((b.support h (Set.inclusion h.subset a)).mpr a.property).choose

theorem map_raw (a : S) : Lie.targetMapLinear b.pinnedMap K (b.raw h a) =
    C.raw (Set.inclusion h.subset a) :=
  ((b.support h (Set.inclusion h.subset a)).mpr a.property).choose_spec

theorem raw_ne_zero (a : S) : b.raw h a ≠ 0 := by
  intro ha
  apply C.nonzero (Set.inclusion h.subset a)
  rw [← b.map_raw h a, ha, map_zero]

theorem raw_mem (a : S) : b.raw h a ∈
    weightSpace b.p.toSplitPinning.inclusion ((b.coordinates h).weight (D.datum.root a)) := by
  let : Mono b.pinnedMap.hom.hom := b.mono h
  rw [← lieKernelHomLinear_mem_weightSpace_iff b.pinnedMap, b.map_raw, b.weight]
  have he : b.p.toSplitPinning.inclusion ≫ b.pinnedMap =
      CommGroupScheme.groupHom b.e.inv ≫ C.p.toSplitPinning.inclusion := by
    rw [← b.pinnedMap_square, ← Category.assoc, ← Category.assoc]
    change _ = (CommGroupScheme.groupHom (b.e.inv ≫ b.e.hom) ≫ _) ≫ _
    rw [Iso.inv_hom_id, show CommGroupScheme.groupHom (𝟙 _) = 𝟙 _ from rfl, Category.id_comp]
  rw [he]
  exact mem_weightSpace_precomp_torus_hom _ _ b.e.inv (C.mem (Set.inclusion h.subset a))

theorem toral (X : ToralPoint D K) :
    ∃ ξ : lieKernel b.p.toSplitPinning.torus.toGrp K,
      IsToralTangent ξ ((b.coordinates h).coordinates X) ∧
        h.expand (X, 0) = move b.g (toralVector b.p.toSplitPinning ξ) := by
  obtain ⟨z, ht, hx⟩ := C.toral X
  let ξ := Lie.targetMap (CommGroupScheme.groupHom b.e.hom) K z
  refine ⟨ξ, ?_, ?_⟩
  · intro chi0
    obtain ⟨χ, rfl⟩ := (b.coordinates h).weight.surjective chi0
    rw [LeviCoordinates.coordinates_apply, b.weight, ← C.L.coordinates_apply X χ, ht]
    change _ = (Lie.characterValue (b.e.inv ≫ C.L.weight χ)
      (z.val ≫ (CommGroupScheme.groupHom b.e.hom).hom.hom) : DualNumber K).snd
    rw [← Lie.characterValue_comp, Iso.hom_inv_id_assoc]
  · apply h.injective
    rw [h.map_expand, show insertRoots h.subset (0 : S → K) = 0 by funext a; simp [insertRoots],
      hx, ← b.move_pinnedMap]
    have he : Lie.targetMapLinear b.pinnedMap K (toralVector b.p.toSplitPinning ξ) =
        toralVector C.p.toSplitPinning z := by
      apply Additive.toMul.injective
      apply Subtype.ext
      have hh := congrArg (fun f => z.val ≫ f.hom.hom) b.pinnedMap_square
      simp only [Grp.comp_hom_hom, ← Category.assoc] at hh
      exact hh
    rw [he, move_apply]

theorem expand_single (a : S) :
    h.expand (0, Pi.single a 1) = move b.g (b.raw h a) := by
  apply h.injective
  rw [h.map_expand, ← b.move_pinnedMap, b.map_raw, move_apply]
  change _ = C.root (Set.inclusion h.subset a)
  rw [← LinearEquiv.eq_symm_apply, Denominator.expand_symm_root]
  refine Prod.ext rfl ?_
  funext c
  change insertRoots h.subset (Pi.single a (1 : K)) c =
    (Pi.single (Set.inclusion h.subset a) 1 : R → K) c
  by_cases hc : c.val ∈ S
  · have he : c = Set.inclusion h.subset ⟨c.val, hc⟩ := rfl
    rw [he, insertRoots_inclusion]
    simp [Pi.single_apply, Subtype.ext_iff, Set.inclusion]
  · have he : c ≠ Set.inclusion h.subset a := fun hca => hc (hca.symm ▸ a.property)
    simp [insertRoots, hc, he]

local instance : Fintype S := Fintype.ofFinite S

theorem expand_roots (z : S → K) :
    h.expand (0, z) = ∑ a : S, z a • move b.g (b.raw h a) := by
  have hz : (0, z) = ∑ a : S, z a • ((0, Pi.single a 1) : ToralPoint D K × (S → K)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · funext a
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [hz, map_sum]
  simp only [map_smul, b.expand_single h]

/-- The inherited expansion is a chart on the original subgroup with the
placed pinning. -/
def chart (b : C.Placement j) (h : C.Subsystem S j) : Chart S P where
  G := H
  ag' := isAffine_of_isAffineHom H.X.hom
  fg := by
    have := h.reductive.smooth
    infer_instance
  sg := h.reductive.smooth
  redG := h.reductive
  p := b.p
  L := b.coordinates h
  g := b.g
  raw := b.raw h
  nonzero := b.raw_ne_zero h
  mem := b.raw_mem h
  expand := h.expand
  toral X := by
    obtain ⟨ξ, ht, hx⟩ := b.toral h X
    exact ⟨ξ, ht, hx.trans (move_apply _ _)⟩
  roots z := by
    rw [b.expand_roots h]
    simp only [move_apply]

theorem restricts : C.Restricts (b.chart h) h.subset j := by
  refine ⟨h.closed, ?_, h.map_expand⟩
  intro a
  refine ⟨a ≫ (CommGroupScheme.groupHom b.e.hom).hom.hom, ?_, ?_⟩
  · rw [point_eq, point_eq, ← Lie.affineBaseChangeEquiv_target]
    apply congrArg (Lie.affineBaseChangeEquiv F K C.G K)
    have he : CommGroupScheme.groupHom b.e.hom ≫ (b.chart h).torusIncl ≫ (BC).map j =
        C.torusIncl := by
      rw [torusIncl, Category.assoc]
      exact b.square
    rw [← he, Grp.comp_hom_hom, Grp.comp_hom_hom, Category.assoc, Category.assoc]
  · intro χ
    change Lie.characterValue ((b.coordinates h).weight χ) _ = _
    rw [b.weight, ← Lie.characterValue_comp, Iso.hom_inv_id_assoc]

end Placement
end Langlands.Endoscopy.Weighted.Facet.Chart
