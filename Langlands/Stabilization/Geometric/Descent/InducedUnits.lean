import Langlands.Stabilization.Geometric.Descent.InducedUnitCoordinates
import Langlands.Stabilization.Geometric.Descent.StableSplitting

/-! # Intrinsic units of the kernel torus and stable splitting -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme hiding geometricPoint
open Global InducedClassNumber TwistedElliptic

variable {F : Type u} [Field F] [NumberField F] {S : Finset (Place F)}
    {Z : CommGroupScheme (Spec (CommRingCat.of F))}
    {G Q : GroupScheme (Spec (CommRingCat.of F))} {K : Levels G}
    {i : Z.toGrp ⟶ G} {q : G ⟶ Q}

theorem BoundedOutside.map_points (p : G ⟶ Q) {x : rationalPoints G} (hx : BoundedOutside S x) :
    BoundedOutside S (rationalPoints.map p x) := by
  intro v hv
  obtain ⟨U, hu, hxv⟩ := hx v hv
  rw [localSection_map]
  exact ⟨U.map (G.affinePointsTarget p (placeCompletion F v)),
    hu.image (G.continuous_affinePointsTarget (placeCompletion F v) p), U.mem_map_of_mem _ hxv⟩

/-- Rational points of the induced torus bounded away from `S`, defined
without a choice of ambient group or level subgroups. -/
def torusUnits (S : Finset (Place F)) (hZ : IsInducedTorus Z) : Subgroup (rationalPoints Z.toGrp) where
  carrier := {z | BoundedOutside S z}
  one_mem' := by
    intro v _
    exact ⟨⊥, by simpa only [Subgroup.coe_bot] using
      (isCompact_singleton (x := (1 : PlaceGroupPoints F Z.toGrp v))), by simp [localSection]⟩
  mul_mem' := by
    have := hZ.isAffine
    intro a b ha hb v hv
    obtain ⟨U, hu, hav⟩ := ha v hv
    obtain ⟨V, hv', hbv⟩ := hb v hv
    simp only [localSection, map_mul]
    exact compact_subgroup_mul (Commute.all _ _) hu hv' hav hbv
  inv_mem' := by
    intro a ha v hv
    obtain ⟨U, hu, hav⟩ := ha v hv
    exact ⟨U, hu, by simpa only [localSection, map_inv] using U.inv_mem hav⟩

/-- Finite generation is insensitive to the choice of Weil decomposition. -/
theorem fg_torusUnits (S : Finset (Place F)) (hZ : IsInducedTorus Z) :
    Group.FG (torusUnits S hZ) := by
  obtain ⟨L, hL, hA, hF, hG, hs, hb⟩ := hZ
  let := hL
  let := hA
  let := hF
  let := hG
  have hz : IsInducedTorus Z := ⟨L, hL, hA, hF, hG, hs, hb⟩
  obtain ⟨n, E, ⟨e⟩⟩ := inducedTorusWeilDecomposition F L Z hs hz
  have : NumberField L := NumberField.of_module_finite F L
  let : Algebra F (∀ i, E i) :=
    @Pi.algebra _ _ (fun i => E i) _ _ (fun i => (E i).algebra)
  let eGroup : Z.toGrp ≅ _ :=
    { hom := e.hom.toMul
      inv := CommGroupScheme.groupHom e.inv
      hom_inv_id := congrArg Additive.toMul e.hom_inv_id
      inv_hom_id := congrArg Additive.toMul e.inv_hom_id }
  let j := eGroup ≪≫ WeilGmRational.unitsIso (modelBasis (F := F) fun i => E i)
  let p := (rationalPoints.map j.hom).comp (torusUnits S hz).subtype
  refine @fg_of_bounded F _ _ n (fun i => E i) _ _ (fun i => (E i).algebra) _ _ _ S p ?_ ?_
  · intro a b he
    apply Subtype.ext
    exact (cancel_mono j.hom.hom.hom).mp he
  · intro a
    exact BoundedOutside.map_points j.hom a.property

namespace CentralQuotient

variable (h : CentralQuotient i q)
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) (hK : HyperspecialOutside S K)

include hS hK in
theorem centralUnits_eq_torusUnits : centralUnits S i K = torusUnits S h.induced := by
  have := h.induced.isAffine
  have := h.source.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  ext z
  rw [mem_centralUnits_iff_bounded h.central hS hK]
  exact ⟨BoundedOutside.of_closed_map i h.closed, BoundedOutside.map_points i⟩

include h hS hK in
theorem fg_centralUnits : Group.FG (centralUnits S i K) := by
  rw [h.centralUnits_eq_torusUnits hS hK]
  exact fg_torusUnits S h.induced

include hS hK in
theorem finite_stableClasses (hsc : HasSimplyConnectedDerivedGroup G) {T : Set (rationalPoints Q)}
    (hd : (Set.range fun t : T => ConjClasses.mk (geometricPoint t.val)).Finite)
    (hl : ∀ t ∈ T, ∃ y : rationalPoints G, SemisimplePoint.IsSemisimple y ∧ BoundedOutside S y ∧
      rationalPoints.map q y = t) :
    (Set.range fun t : T => {b | StableConjugate h.target t.val b}).Finite := by
  have := h.fg_centralUnits hS hK
  exact h.finite_stableClasses_of_lifts hsc hS hK hd hl

end CentralQuotient

end Langlands.Stabilization.Geometric.Descent
