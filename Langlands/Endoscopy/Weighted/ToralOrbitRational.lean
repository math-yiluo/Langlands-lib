import Langlands.Endoscopy.Weighted.ToralOrbitDescent
import Langlands.Endoscopy.SimultaneousTransfer.RationalClassOpen
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # Closedness of rational orbits of toral points -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.TorusFixedOrbit

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {X : Over (Spec (CommRingCat.of F))}

private theorem eq_of_to_mk_id {S : Scheme.{u}} {T : Over S} (f g : T ⟶ Over.mk (𝟙 S)) :
    f = g := by
  ext
  simpa using (Over.w f).trans (Over.w g).symm

section Orbit

variable (a : SchemeAction G X)

/-- The orbit morphism `g ↦ g • y` of `G` to `X` through a rational point `y`. -/
def orbitMap (y : RationalPoint F X) : G.X ⟶ X :=
  a.act (𝟙 G.X) (toUnit G.X ≫ y)

theorem comp_orbitMap (y : RationalPoint F X) {Y : Over (Spec (CommRingCat.of F))}
    (h : Y ⟶ G.X) : h ≫ orbitMap a y = a.act h (toUnit Y ≫ y) := by
  rw [orbitMap, SchemeAction.naturality, Category.comp_id, ← Category.assoc,
    toUnit_unique (h ≫ toUnit G.X) (toUnit Y)]

theorem rational_comp_orbitMap (y : RationalPoint F X) (g : rationalPoints G) :
    g ≫ orbitMap a y = a.act g y := by
  rw [comp_orbitMap, show toUnit (Over.mk (𝟙 (Spec (CommRingCat.of F)))) = 𝟙 _ from
    eq_of_to_mk_id _ _, Category.id_comp]

theorem self_mem_geometricOrbit (y : RationalPoint F X) : y ∈ geometricOrbit a y :=
  ⟨1, by rw [SchemeAction.act_one]⟩

variable {a} in
theorem act_mem_geometricOrbit {y w : RationalPoint F X} (hw : w ∈ geometricOrbit a y)
    (h : rationalPoints G) : a.act h w ∈ geometricOrbit a y := by
  obtain ⟨g, hg⟩ := hw
  refine ⟨(toUnit _ ≫ h) * g, ?_⟩
  rw [SchemeAction.naturality, hg, SchemeAction.act_mul]

variable {a} in
theorem geometricOrbit_subset_of_mem {y w : RationalPoint F X} (hw : w ∈ geometricOrbit a y) :
    geometricOrbit a w ⊆ geometricOrbit a y := by
  obtain ⟨g, hg⟩ := hw
  rintro z ⟨g', hg'⟩
  exact ⟨g' * g, by rw [hg', hg, SchemeAction.act_mul]⟩

variable {a} in
theorem mem_geometricOrbit_symm {y w : RationalPoint F X} (hw : w ∈ geometricOrbit a y) :
    y ∈ geometricOrbit a w := by
  obtain ⟨g, hg⟩ := hw
  refine ⟨g⁻¹, ?_⟩
  rw [hg, ← SchemeAction.act_mul, inv_mul_cancel, SchemeAction.act_one]

variable {a} in
/-- The geometric orbit of any of its members is the same orbit. -/
theorem geometricOrbit_eq_of_mem {y w : RationalPoint F X} (hw : w ∈ geometricOrbit a y) :
    geometricOrbit a w = geometricOrbit a y :=
  (geometricOrbit_subset_of_mem hw).antisymm
    (geometricOrbit_subset_of_mem (mem_geometricOrbit_symm hw))

end Orbit

/-- Changing coefficients of a rational point to `L` is composition with the structure map. -/
theorem changeRing_rationalPointEquiv (L : Type u) [Field L] [Algebra F L]
    (w : RationalPoint F X) :
    RingPoint.changeRing (Algebra.ofId F L) (rationalPointEquiv F X w) =
      toUnit (ringTest F L) ≫ w := by
  rw [show RingPoint.changeRing (Algebra.ofId F L) (rationalPointEquiv F X w) =
    (ringTestMap F (Algebra.ofId F L) ≫ (ringTestSelfIso F).hom) ≫ w by
      change ringTestMap F _ ≫ ((ringTestSelfIso F).hom ≫ w ≫ 𝟙 X) = _
      simp]
  exact congrArg (· ≫ w) (eq_of_to_mk_id _ _)

/-- Every coordinate function killed by the pullback of the orbit morphism through `y`
vanishes at each rational point of the geometric orbit of `y`. -/
theorem eval_eq_zero_of_mem_geometricOrbit [IsAffine G.X.left] [IsAffine X.left] (a : SchemeAction G X)
    {y w : RationalPoint F X} (hw : w ∈ geometricOrbit a y) (u : AffineCoordinateRing F X)
    (hu : affineCoordinatePullback F (orbitMap a y) u = 0) :
    affineSchemePointEquiv F X F (rationalPointEquiv F X w) u = 0 := by
  obtain ⟨g, hg⟩ := hw
  have hz : RingPoint.changeRing (Algebra.ofId F (AlgebraicClosure F))
      (rationalPointEquiv F X w) = (g : RingPoint F G.X (AlgebraicClosure F)) ≫ orbitMap a y := by
    rw [changeRing_rationalPointEquiv, hg, comp_orbitMap]
  have h := congrArg (fun q => affineSchemePointEquiv F X (AlgebraicClosure F) q u) hz
  have h2 : affineSchemePointEquiv F X (AlgebraicClosure F)
      ((g : RingPoint F G.X (AlgebraicClosure F)) ≫ orbitMap a y) u = 0 := by
    rw [affineSchemePointEquiv_natural (f := orbitMap a y) (p := g), AlgPoint.precomp_apply, hu]
    exact map_zero _
  simp only [affineSchemePointEquiv_changeRing, AlgPoint.mapCoefficients_apply] at h
  apply (algebraMap F (AlgebraicClosure F)).injective
  rw [map_zero]
  exact h.trans h2

/-- Translation by a rational point of `G` is continuous on rational points of `X`. -/
theorem continuous_act [TopologicalSpace F] [IsAffine X.left] (a : SchemeAction G X)
    (h : rationalPoints G) :
    @Continuous _ _ (rationalPointTopology F X) (rationalPointTopology F X)
      (fun w : RationalPoint F X => a.act h w) := by
  have key : (fun w : RationalPoint F X => a.act h w) =
      fun w => w ≫ a.act (toUnit X ≫ h) (𝟙 X) := by
    funext w
    rw [SchemeAction.naturality, Category.comp_id, ← Category.assoc,
      eq_of_to_mk_id (w ≫ toUnit X) (𝟙 _), Category.id_comp]
  rw [key]
  exact continuous_rationalPointMap F _

/-- Over a nonarchimedean local field of characteristic zero, the rational orbit of a rational
point `y` under a connected reductive group is cut out from the rational points of its
geometric orbit by an open set. -/
theorem exists_isOpen_inter_geometricOrbit [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) [IsAffine X.left] [LocallyOfFiniteType X.hom]
    (a : SchemeAction G X) (y : RationalPoint F X) :
    ∃ U : Set (RationalPoint F X), @IsOpen _ (rationalPointTopology F X) U ∧
      U ∩ geometricOrbit a y = Set.range fun g : rationalPoints G => a.act g y := by
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : IsIntegral G.X.left := CharacterLatticeProof.isIntegral_of_smooth F G.X.hom
  let : IsDomain (AffineCoordinateRing F G.X) := inferInstanceAs (IsDomain Γ(G.X.left, ⊤))
  have : Algebra.FiniteType F (AffineCoordinateRing F G.X) :=
    (affineCoordinate_finiteType_iff F G.X).mpr inferInstance
  have : Algebra.FiniteType F (AffineCoordinateRing F X) :=
    (affineCoordinate_finiteType_iff F X).mpr inferInstance
  let φ := affineCoordinatePullback F (orbitMap a y)
  obtain ⟨f, hf0, V, hV, hVeq⟩ := SimultaneousTransfer.exists_isOpen_inter_eq_image F φ
  obtain ⟨x₀, hx₀⟩ := SimultaneousTransfer.exists_eval_ne_zero hG f hf0
  let _ : TopologicalSpace (RationalPoint F X) := rationalPointTopology F X
  let e := affineRationalPointHomeomorph F X
  have he : ∀ g : rationalPoints G, e (a.act g y) =
      AlgPoint.precomp φ (affineSchemePointEquiv F G.X F (rationalPointEquiv F G.X g)) := by
    intro g
    rw [← rational_comp_orbitMap, affineRationalPointHomeomorph_apply]
    exact affineRationalPoint_natural F _ g
  refine ⟨⋃ h : rationalPoints G, (fun w => a.act h w) ⁻¹' (e ⁻¹' V),
    isOpen_iUnion fun h => (hV.preimage e.continuous).preimage (continuous_act a h), ?_⟩
  ext w
  constructor
  · rintro ⟨hwU, hwΩ⟩
    obtain ⟨h, hh⟩ := Set.mem_iUnion.mp hwU
    have hmem : e (a.act h w) ∈ V ∩ {z | ∀ u, φ u = 0 → z u = 0} := by
      refine ⟨hh, fun u hu => ?_⟩
      rw [affineRationalPointHomeomorph_apply]
      exact eval_eq_zero_of_mem_geometricOrbit a (act_mem_geometricOrbit hwΩ h) u hu
    rw [hVeq] at hmem
    obtain ⟨p, -, hp⟩ := hmem
    let g : rationalPoints G := (rationalPointEquiv F G.X).symm
      ((affineSchemePointEquiv F G.X F).symm p)
    have hg : e (a.act g y) = e (a.act h w) := by
      rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hp]
    refine ⟨h⁻¹ * g, ?_⟩
    change a.act (h⁻¹ * g) y = w
    rw [SchemeAction.act_mul, e.injective hg, ← SchemeAction.act_mul, inv_mul_cancel,
      SchemeAction.act_one]
  · rintro ⟨g, rfl⟩
    refine ⟨Set.mem_iUnion.mpr ⟨x₀ * g⁻¹, ?_⟩,
      act_mem_geometricOrbit (self_mem_geometricOrbit a y) g⟩
    change e (a.act (x₀ * g⁻¹) (a.act g y)) ∈ V
    rw [← SchemeAction.act_mul, inv_mul_cancel_right, he]
    have h : AlgPoint.precomp φ (affineSchemePointEquiv F G.X F (rationalPointEquiv F G.X x₀)) ∈
        V ∩ {z | ∀ u, φ u = 0 → z u = 0} := by
      rw [hVeq]
      exact ⟨_, hx₀, rfl⟩
    exact h.1

/-- Let `G` be a connected reductive group over a nonarchimedean local field `F` of
characteristic zero, acting on an affine scheme `X` of finite type, and let `v` be a rational
point of `X` fixed by every point of a maximal torus of `G`. Then the orbit `G(F) • v` is
closed in the rational points of `X`. -/
theorem isClosed_range_act_of_torus [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) [IsAffine X.left] [LocallyOfFiniteType X.hom]
    (a : SchemeAction G X) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {j : T.toGrp ⟶ G} (hj : IsMaximalTorus j) (v : RationalPoint F X)
    (hv : ∀ (Z : Over (Spec (CommRingCat.of F))) (t : Z ⟶ T.X),
      a.act (t ≫ j.hom.hom) (toUnit Z ≫ v) = toUnit Z ≫ v) :
    @IsClosed (RationalPoint F X) (rationalPointTopology F X)
      (Set.range fun g : rationalPoints G => a.act g v) := by
  let _ : TopologicalSpace (RationalPoint F X) := rationalPointTopology F X
  have hclosed := isClosed_geometricOrbit hG a hj v hv
  choose U hU hUeq using exists_isOpen_inter_geometricOrbit hG a
  have hR : ∀ z w : RationalPoint F X, w ∈ Set.range (fun g : rationalPoints G => a.act g z) ↔
      w ∈ U z ∧ w ∈ geometricOrbit a z := by
    intro z w
    rw [← hUeq z]
    rfl
  have key : Set.range (fun g : rationalPoints G => a.act g v) = geometricOrbit a v ∩
      (⋃ z ∈ geometricOrbit a v \ Set.range (fun g : rationalPoints G => a.act g v), U z)ᶜ := by
    ext w
    constructor
    · intro hw
      have hw' := (hR v w).1 hw
      refine ⟨hw'.2, ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      rintro z ⟨hzO, hzR⟩ hwU
      apply hzR
      have hwz : w ∈ Set.range fun g : rationalPoints G => a.act g z :=
        (hR z w).2 ⟨hwU, by rw [geometricOrbit_eq_of_mem hzO]; exact hw'.2⟩
      obtain ⟨c, rfl⟩ := hwz
      obtain ⟨b, hb⟩ := hw
      refine ⟨c⁻¹ * b, ?_⟩
      change a.act (c⁻¹ * b) v = z
      rw [SchemeAction.act_mul, show a.act b v = a.act c z from hb, ← SchemeAction.act_mul,
        inv_mul_cancel, SchemeAction.act_one]
    · rintro ⟨hwO, hwU⟩
      by_contra hwR
      apply hwU
      simp only [Set.mem_iUnion]
      exact ⟨w, ⟨hwO, hwR⟩, ((hR w w).1 ⟨1, SchemeAction.act_one a w⟩).1⟩
  rw [key]
  exact hclosed.inter (isOpen_biUnion fun z _ => hU z).isClosed_compl

end Langlands.Endoscopy.Weighted.TorusFixedOrbit
