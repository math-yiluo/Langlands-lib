import Langlands.Endoscopy.Weighted.FacetRootRestriction
import Langlands.Endoscopy.Weighted.FacetSplitChartRelations
import Langlands.Endoscopy.Weighted.FacetInitialExpansionProof
import Langlands.GroupScheme.Lie.LinearBaseChangeNaturality
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Reductive.RootPinningFromSplitTorus
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof

/-! # Inducing a split chart on a subgroup with prescribed root lines -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet.SplitChart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {R W : Set D.I} {k : Type r} [Field k]
  {M : SplitChart W k} {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
  {j : H ⟶ M.G}

local notation "K" => AlgebraicClosure k
local notation "BC" => GroupScheme.baseChange (algebraBaseMap k K)
attribute [local instance] Facet.splitAffineBaseChange

/-- Rationality of a split chart passes to any restriction defined over the base field. -/
theorem Restricts.rational {S : SplitChart R k} {h : R ⊆ W} {f : S.G ⟶ M.G}
    (hf : M.Restricts S h f) (hM : M.Rational) : S.Rational := by
  have hg (σ : Gal(K/k)) (v : Additive (lieKernel S.G K)) :
      Lie.targetMapLinear f K (σ • v) = σ • Lie.targetMapLinear f K v :=
    lieKernelHomLinear_map f σ.toAlgHom v
  constructor
  · intro σ X
    apply hf.injective
    rw [hg, hf.map_toral, hf.map_toral, hM.tangent]
  · intro σ a
    apply hf.injective
    rw [hg, hf.map_root, hM.root]

/-- A reductive closed subgroup containing the chart torus, detected on the geometric
root lines by the indicated subset of indices. -/
structure Subsystem (M : SplitChart W k) (R : Set D.I)
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom] (j : H ⟶ M.G) : Prop where
  subset : R ⊆ W
  closed : IsClosedSubgroup j
  reductive : IsConnectedReductive H
  torus : ∃ t : M.p.torus.toGrp ⟶ H, t ≫ j = M.p.inclusion
  support (a : W) : M.raw a ∈ LinearMap.range (Lie.targetMapLinear ((BC).map j) K) ↔ a.val ∈ R

namespace Subsystem

variable (h : M.Subsystem R j)

def lift (h : M.Subsystem R j) : M.p.torus.toGrp ⟶ H := h.torus.choose

theorem lift_comp : h.lift ≫ j = M.p.inclusion := h.torus.choose_spec

theorem geometric_comp : (BC).map h.lift ≫ (BC).map j = M.p.toSplitPinning.inclusion := by
  rw [← Functor.map_comp, h.lift_comp]
  rfl

/-- A geometric pinning with exactly the torus of the ambient chart. -/
def pinning (h : M.Subsystem R j) : GaloisPinningData k K H := by
  let t := (BC).map h.lift
  have hH := connectedReductiveFieldExtensionStatement k K H h.reductive
  have ht : IsMaximalTorus (T := M.p.toSplitPinning.torus) t :=
    IsMaximalTorus.of_comp (h.closed.baseChange (algebraBaseMap k K)) (by
      rw [show t ≫ (BC).map j = _ from h.geometric_comp]
      exact M.p.isMaximalTorus)
  have hd := rootDatumExistence K _ hH _ M.p.isSplitTorus _ ht
  let J := hd.choose
  letI : Finite J := hd.choose_spec.choose
  let P := hd.choose_spec.choose_spec.choose
  have hP := hd.choose_spec.choose_spec.choose_spec
  letI : P.IsReduced := hP.2
  let b := Langlands.LinearAlgebra.RootDatumBase.base P
  exact {
    torus := M.p.torus
    inclusion := h.lift
    isConnectedReductive := hH
    isSplitTorus := M.p.isSplitTorus
    isMaximalTorus := ht
    rootIndex := J
    rootDatum := P
    isRootDatum := hP.1
    isReduced := hP.2
    base := b
    pinning := RootPinning.ofSplitMaximalTorus hH M.p.isSplitTorus t ht P hP.1 b }

theorem split [LocallyOfFiniteType H.X.hom] (σ : Gal(K/k)) : h.pinning.galoisAction σ = 1 := by
  apply StarActionIndependence.equiv_ext_of_weightMap
  intro χ
  rw [StarActionIndependence.galoisAction_weightMap_apply]
  have he := StarActionIndependence.galoisAction_weightMap_apply M.p σ χ
  rw [M.split] at he
  exact he.symm

/-- Restrict the indexing and the character and coroot coordinates. -/
def coordinates (h : M.Subsystem R j) : LeviCoordinates h.pinning.toSplitPinning D R := by
  letI : Mono ((BC).map j).hom.hom := (h.closed.baseChange (algebraBaseMap k K)).mono_overHom
  refine M.L.ofRootImage (e := Iso.refl M.p.toSplitPinning.torus) (j := (BC).map j)
    ?_ M.mem M.nonzero h.subset h.support
  change (𝟙 _ ≫ (BC).map h.lift) ≫ _ = _
  rw [Category.id_comp, h.geometric_comp]

theorem weight (χ : D.X) : h.coordinates.weight χ = M.L.weight χ := by
  change 𝟙 _ ≫ M.L.weight χ = M.L.weight χ
  rw [Category.id_comp]

/-- Lift each prescribed vector of the ambient chart. -/
def raw (h : M.Subsystem R j) (a : R) : Additive (lieKernel ((BC).obj H) K) :=
  ((h.support (Set.inclusion h.subset a)).mpr a.property).choose

theorem map_raw (a : R) : Lie.targetMapLinear ((BC).map j) K (h.raw a) =
    M.raw (Set.inclusion h.subset a) :=
  ((h.support (Set.inclusion h.subset a)).mpr a.property).choose_spec

theorem raw_ne_zero (a : R) : h.raw a ≠ 0 := by
  intro ha
  apply M.nonzero (Set.inclusion h.subset a)
  rw [← h.map_raw a, ha, map_zero]

theorem raw_mem (a : R) : h.raw a ∈ weightSpace h.pinning.toSplitPinning.inclusion
    (h.coordinates.weight (D.datum.root a)) := by
  let : Mono ((BC).map j).hom.hom := (h.closed.baseChange (algebraBaseMap k K)).mono_overHom
  rw [← lieKernelHomLinear_mem_weightSpace_iff ((BC).map j), h.map_raw, h.weight]
  change _ ∈ weightSpace (T := M.p.toSplitPinning.torus) ((BC).map h.lift ≫ (BC).map j) _
  rw [h.geometric_comp]
  exact M.mem (Set.inclusion h.subset a)

local instance finiteIndices {S : Set D.I} : Fintype S := Fintype.ofFinite S

/-- The chart on the subgroup obtained by decomposing its Lie algebra using the lifted
vectors and the tangent vectors of the common torus. -/
def chart (h : M.Subsystem R j) : SplitChart R k := by
  letI : Smooth H.X.hom := h.reductive.smooth
  let p := h.pinning.toSplitPinning
  letI := p.isSplitTorus.isAffineHom
  let E := ((InitialExpansion.toralEquiv h.coordinates).symm.prodCongr
    (LinearEquiv.refl K (R → K))).trans
      (InitialExpansion.decomposition p h.coordinates h.raw h.raw_ne_zero h.raw_mem)
  have hE (X : ToralPoint D K) (z : R → K) :
      E (X, z) = Lie.targetMapLinear p.inclusion K
        ((InitialExpansion.toralEquiv h.coordinates).symm X) + ∑ a, z a • h.raw a := by
    change InitialExpansion.decomposition p h.coordinates h.raw h.raw_ne_zero h.raw_mem
      ((InitialExpansion.toralEquiv h.coordinates).symm X, z) = _
    rw [InitialExpansion.decomposition_apply, InitialExpansion.combination_apply]
  exact {
    G := H
    ag' := isAffine_of_isAffineHom H.X.hom
    redG := h.reductive
    p := h.pinning
    split := h.split
    L := h.coordinates
    raw := h.raw
    nonzero := h.raw_ne_zero
    mem := h.raw_mem
    expand := E.trans (Lie.kernelBaseChangeLinearEquiv k K H K)
    toral := fun X => ⟨((InitialExpansion.toralEquiv h.coordinates).symm X).toMul,
      InitialExpansion.isToralTangent_toralEquiv_symm h.coordinates X, by
        change Lie.kernelBaseChangeLinearEquiv k K H K (E (X, 0)) = _
        rw [hE]
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
        rfl⟩
    roots := fun z => by
      change Lie.kernelBaseChangeLinearEquiv k K H K (E (0, z)) = _
      rw [hE, map_zero, map_zero, zero_add, map_sum]
      simp only [map_smul] }

theorem map_root (a : R) : Lie.targetMapLinear j K (h.chart.root a) =
    M.root (Set.inclusion h.subset a) := by
  change Lie.targetMapLinear j K (Lie.kernelBaseChangeLinearEquiv k K H K (h.raw a)) = _
  rw [← Lie.kernelBaseChangeLinearEquiv_target, h.map_raw]
  rfl

theorem map_toral (X : ToralPoint D K) : Lie.targetMapLinear j K (h.chart.expand (X, 0)) =
    M.expand (X, 0) := by
  obtain ⟨ξ, ht, hx⟩ := h.chart.toral X
  obtain ⟨ζ, ht', hx'⟩ := M.toral X
  have ht₀ : IsToralTangent (T := M.p.toSplitPinning.torus) ξ (M.L.coordinates X) := by
    intro χ
    obtain ⟨χ, rfl⟩ := M.L.weight.surjective χ
    erw [M.L.coordinates_apply, ← h.weight]
    exact (h.coordinates.coordinates_apply X χ).symm.trans (ht _)
  have he := IsToralTangent.eq_of_isSplitTorus M.p.isSplitTorus ht₀ ht'
  rw [hx, hx']
  erw [← Lie.kernelBaseChangeLinearEquiv_target k K K j]
  apply congrArg (Lie.kernelBaseChangeLinearEquiv k K M.G K)
  apply Additive.toMul.injective
  apply Subtype.ext
  change (ξ.val ≫ ((BC).map h.lift).hom.hom) ≫ ((BC).map j).hom.hom =
    ζ.val ≫ M.p.toSplitPinning.inclusion.hom.hom
  erw [Category.assoc, ← Grp.comp_hom_hom, h.geometric_comp, he]

private theorem sum_insertRoots {V : Type*} [AddCommMonoid V] [Module K V]
    (i : R ⊆ W) (z : R → K) (v : W → V) :
    ∑ a : R, z a • v (Set.inclusion i a) = ∑ b : W, insertRoots i z b • v b := by
  refine Fintype.sum_of_injective (Set.inclusion i) (Set.inclusion_injective i) _ _
    (fun b hb => ?_) (fun a => ?_)
  · have hbr : b.val ∉ R := fun ha => hb ⟨⟨b.val, ha⟩, rfl⟩
    simp [insertRoots, hbr]
  · simp [insertRoots, Set.inclusion, a.property]

theorem map_roots (z : R → K) : Lie.targetMapLinear j K (h.chart.expand (0, z)) =
    M.expand (0, insertRoots h.subset z) := by
  rw [h.chart.roots, M.roots, map_sum]
  change (∑ a : R, Lie.targetMapLinear j K (z a • h.chart.root a)) =
    ∑ b : W, insertRoots h.subset z b • M.root b
  simp only [map_smul, h.map_root]
  exact sum_insertRoots h.subset z M.root

theorem restricts : M.Restricts h.chart h.subset j := by
  refine ⟨h.closed, ?_, ?_⟩
  · intro a
    refine ⟨a, ?_, fun χ => ?_⟩
    · change Lie.affineBaseChangeEquiv k K H K (a ≫ ((BC).map h.lift).hom.hom) ≫ j.hom.hom = _
      rw [← Lie.affineBaseChangeEquiv_target, Category.assoc, ← Grp.comp_hom_hom,
        h.geometric_comp]
      rfl
    · change Lie.characterValue (h.coordinates.weight χ) a = _
      rw [h.weight]
  · intro X z
    have add (Y : ToralPoint D K) {S : Set D.I} (v : S → K) :
        (Y, v) = (Y, (0 : S → K)) + (0, v) := by simp
    rw [add X z, map_add, map_add, add X (insertRoots h.subset z), map_add]
    exact congrArg₂ (· + ·) (h.map_toral X) (h.map_roots z)

theorem rational (hM : M.Rational) : h.chart.Rational := h.restricts.rational hM

end Subsystem
end Langlands.Endoscopy.Weighted.Facet.SplitChart
