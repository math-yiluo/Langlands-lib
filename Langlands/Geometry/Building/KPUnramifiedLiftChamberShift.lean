import Langlands.Geometry.Building.KPUnramifiedLiftParahoricDescent
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadProduct
import Langlands.Geometry.Building.KPLocalMoyPrasadProductWith
import Langlands.Geometry.Building.UnramifiedValuationDescentReduction
import Langlands.Geometry.Building.UnramifiedApartmentDescentTorsor
import Langlands.Geometry.Building.ActualAffineRootLocalFiniteness
import Langlands.Geometry.Building.AffineWeylFacetFixing
import Langlands.Geometry.Building.ChamberIwahoriProof

/-!
# Shifting a point of the apartment into a chamber

Let `L` be a special-torus apartment lift of building data `P` of `G` over `F`, with
`ι : G(F) → G(K)`, `K = F^ur`. This module proves:

* the lift is compatible with translations by real cocharacters of the maximal split torus
  `S`: `e (v + y) = v_K + e y`, where `v_K` is the image of `v` in the real cocharacters of
  the special torus (the lifted points are the unique `Aut(K/F)`-fixed points with the given
  restriction, KP §9.6);
* for `r > 0` and every point `x`, some point `x'` of an open chamber `C` of the apartment
  over `F` is so close to `x` that `G(K)ᵐᶜ_{e x, r} ⊆ G(K)_{e x', 0}`; with the depth-zero
  descent this gives `ι⁻¹(G(K)ᵐᶜ_{e x, r}) ⊆ P_{x'}`, the Iwahori subgroup of `C`.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

private instance chamberShiftAffineHom {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

namespace ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G} {t : P.UnramifiedComparisonTorus}
    (L : t.ApartmentLift)

/-- The image `v_K` in the real cocharacters of the special torus of a real cocharacter `v`
of the maximal split torus. -/
abbrev descentVector (v : V P.S) : V L.buildingData.S :=
  descentCocharacterMap F (UnramifiedClosure F) t.f P.isMaximalSplitTorus.isSplitSubtorus.1 v

/-- **Translation compatibility of the lift.** `e (v + y) = v_K + e y`. -/
theorem e_vadd (v : V P.S) (y : P.Apartment) :
    (L.e ((Submodule.Quotient.mk v : TranslationSpace P.i) +ᵥ y)).val =
      L.descentVector v +ᵥ (L.e y).val := by
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  let z : L.apartment.Apartment :=
    ⟨L.descentVector v +ᵥ (L.e y).val, L.apartment.vadd_mem (L.e y).mem _⟩
  have hz : ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
      RootFunctionFamily.galoisAction F (inertiaFixedField F) t.T G σ z.val = z.val := by
    intro σ
    change RootFunctionFamily.galoisAction F (inertiaFixedField F) t.T G σ
        (L.descentVector v +ᵥ (L.e y).val) = L.descentVector v +ᵥ (L.e y).val
    rw [RootFunctionFamily.galoisAction_vadd, galoisCocharacterAction_descentCocharacterMap,
      L.fixed y σ]
  have heq : L.e ((Submodule.Quotient.mk v : TranslationSpace P.i) +ᵥ y) = z := by
    refine unramified_eq_of_torusFieldRestricted_eq P.isConnectedReductive
      P.isMaximalSplitTorus t.factor t.isMaximalSplitTorus L.oppositeFactorPairs L.apartment
      _ z (L.fixed _) hz ?_
    rw [← L.restrict ((Submodule.Quotient.mk v : TranslationSpace P.i) +ᵥ y)]
    change v +ᵥ y.val = _
    rw [L.restrict y]
    exact (torusFieldRestrictedRootFunctionFamily_descent_vadd t.f t.iT
      P.isMaximalSplitTorus.isSplitSubtorus.1 t.isMaximalSplitTorus.isSplitSubtorus.1
      L.oppositeFactorPairs (L.apartment.isRootDatumValuation_of_mem (L.e y).mem)
      (L.apartment.isRootDatumValuation_of_mem z.mem) v rfl).symm
  rw [heq]

/-- Root filtrations at `e y` and `e (v + y)` compare through the shift `b(v_K)`. -/
theorem filtration_le_filtration_vadd (y : P.Apartment) (v : V P.S)
    (b : characterLattice L.buildingData.S) (s r : ℝ)
    (h : r ≤ s + eval L.buildingData.S b (L.descentVector v)) :
    L.buildingData.filtration (L.e y) b s ≤
      L.buildingData.filtration (L.e ((Submodule.Quotient.mk v : TranslationSpace P.i) +ᵥ y))
        b r := by
  intro g hg
  rw [KPApartmentData.mem_filtration] at hg ⊢
  refine ⟨hg.1, ?_⟩
  rw [L.e_vadd v y, RootFunctionFamily.vadd_apply]
  have hval := hg.2
  generalize (L.e y).val b g = w at hval ⊢
  induction w using WithTop.recTopCoe with
  | top => simp
  | coe a =>
    have has : s ≤ a := WithTop.coe_le_coe.mp hval
    rw [← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (by linarith)

/-- If `b(v_K) ≥ -r` for every relative root `b` of the special torus, then
`G(K)ᵐᶜ_{e y, r} ⊆ G(K)_{e (v + y), 0}`. -/
theorem minimalCongruentMoyPrasad_le_moyPrasad_zero_vadd (y : P.Apartment) (v : V P.S)
    (r : ℝ≥0)
    (h : ∀ b ∈ relativeRoots L.buildingData.i,
      -(r : ℝ) ≤ eval L.buildingData.S b (L.descentVector v)) :
    L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e y) r ≤
      L.buildingData.moyPrasad L.centralizer_isTorus
        (L.e ((Submodule.Quotient.mk v : TranslationSpace P.i) +ᵥ y)) 0 := by
  rw [← L.buildingData.minimalCongruentMoyPrasad_zero L.centralizer_isTorus,
    MaximalUnramified.BuildingData.minimalCongruentMoyPrasad,
    MaximalUnramified.BuildingData.minimalCongruentMoyPrasad,
    MaximalUnramified.BuildingData.moyPrasadWith_eq_sup,
    MaximalUnramified.BuildingData.moyPrasadWith_eq_sup]
  refine sup_le_sup (L.buildingData.torusImageWith_antitone _
    (L.buildingData.minimalCongruentTorusFiltration_antitone L.centralizer_isTorus)
    (zero_le : (0 : ℝ≥0) ≤ r)) ?_
  rw [KPApartmentData.sharpFiltration_eq_iSup, KPApartmentData.sharpFiltration_eq_iSup]
  refine iSup_mono fun b => ?_
  apply L.filtration_le_filtration_vadd y v b.1 r 0
  have := h b.1 b.2
  push_cast
  linarith

/-- A segment from a point of the closure of a regular facet towards a regular point of it
consists of regular points, except its starting point. -/
private theorem isRegular_smul_vsub_vadd {V A : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V A] {Ψ : Set (A →ᵃ[ℝ] ℝ)} {c x : A}
    (hc : AffineRootSystem.GalleryGeometry.IsRegular Ψ c)
    (hx : x ∈ AffineRootSystem.facetClosure Ψ c) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    AffineRootSystem.GalleryGeometry.IsRegular Ψ (s • (c -ᵥ x) +ᵥ x) := by
  intro ψ hψ
  rw [AffineRootSystem.GalleryGeometry.apply_smul_vadd, AffineMap.linear_apply_vsub, vsub_eq_sub]
  have hcψ := hc ψ hψ
  have hxψ := hx ψ hψ
  rcases lt_or_gt_of_ne hcψ with hneg | hpos
  · have hx0 : ψ x ≤ 0 := by
      rcases hxψ with h0 | hsg
      · exact le_of_eq (sign_eq_zero_iff.mp h0)
      · rw [sign_neg hneg] at hsg
        exact le_of_lt (sign_eq_neg_one_iff.mp hsg)
    nlinarith
  · have hx0 : 0 ≤ ψ x := by
      rcases hxψ with h0 | hsg
      · exact le_of_eq (sign_eq_zero_iff.mp h0).symm
      · rw [sign_pos hpos] at hsg
        exact le_of_lt (sign_eq_one_iff.mp hsg)
    nlinarith

/-- **Chamber shift.** For `r > 0` and every point `x` there is a real cocharacter `v` of `S`
such that `x' = v + x` lies on no affine root hyperplane and `b(v_K) ≥ -r` for every relative
root `b` of the special torus. -/
theorem exists_regular_vadd (x : P.Apartment) (r : ℝ≥0) (hr : 0 < r) :
    ∃ v : V P.S,
      AffineRootSystem.GalleryGeometry.IsRegular P.affineRoots
        ((Submodule.Quotient.mk v : TranslationSpace P.i) +ᵥ x) ∧
      ∀ b ∈ relativeRoots L.buildingData.i,
        -(r : ℝ) ≤ eval L.buildingData.S b (L.descentVector v) := by
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  have : LocallyOfFiniteType (baseChanged F (UnramifiedClosure F) G).X.hom := by
    change LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
    infer_instance
  obtain ⟨c, hc, hxc⟩ :=
    (P.toValuationBuildingData.isLocallyFiniteReflectionArrangement_of_hasOppositeFactorPairs
      P.hasOppositeFactorPairs).exists_regularPoint_closure x
  obtain ⟨v₀, hv₀⟩ := Submodule.Quotient.mk_surjective (rootAnnihilator P.i) (c -ᵥ x)
  have hfin : (relativeRoots L.buildingData.i).Finite :=
    L.buildingData.isMaximalSplitTorus.isSplitSubtorus.1.finite_relativeRoots L.buildingData.i
  obtain ⟨M, hM⟩ := (hfin.image fun b => |eval L.buildingData.S b (L.descentVector v₀)|).bddAbove
  have hM0 : ∀ b ∈ relativeRoots L.buildingData.i,
      |eval L.buildingData.S b (L.descentVector v₀)| ≤ M :=
    fun b hb => hM ⟨b, hb, rfl⟩
  set M' := max M 0 + 1 with hM'
  have hM'pos : 0 < M' := by positivity
  set s : ℝ := min 1 ((r : ℝ) / M') with hs
  have hspos : 0 < s := lt_min one_pos (div_pos (by exact_mod_cast hr) hM'pos)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsr : s * M' ≤ r := by
    calc s * M' ≤ ((r : ℝ) / M') * M' :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hM'pos.le
      _ = r := div_mul_cancel₀ _ hM'pos.ne'
  refine ⟨s • v₀, ?_, ?_⟩
  · have hmk : (Submodule.Quotient.mk (s • v₀) : TranslationSpace P.i) = s • (c -ᵥ x) := by
      rw [Submodule.Quotient.mk_smul, hv₀]
    rw [hmk]
    exact isRegular_smul_vsub_vadd hc hxc hspos hs1
  · intro b hb
    have hdesc : eval L.buildingData.S b (L.descentVector (s • v₀)) =
        s * eval L.buildingData.S b (L.descentVector v₀) := by
      simp only [descentVector, map_smul, smul_eq_mul]
    rw [hdesc]
    have hab := neg_abs_le (eval L.buildingData.S b (L.descentVector v₀))
    have hbM : |eval L.buildingData.S b (L.descentVector v₀)| ≤ M' :=
      (hM0 b hb).trans (by rw [hM']; linarith [le_max_left M 0])
    nlinarith

/-- **The positive-depth groups lie in an Iwahori subgroup.** For `r > 0` and every point
`x`, there are a chamber `C` and a point `x' ∈ C` with
`ι⁻¹(G(K)ᵐᶜ_{e x, r}) ⊆ P_{x'} = P_C`. -/
theorem exists_chamber_comap_minimalCongruentMoyPrasad_le (hP : P.SatisfiesApartmentAxioms)
    (x : P.Apartment) (r : ℝ≥0) (hr : 0 < r) :
    ∃ (C : Set P.Apartment) (x' : P.Apartment),
      AffineRootSystem.IsChamber P.affineRoots C ∧ x' ∈ C ∧
      (L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r).comap
          (rationalExtend F (UnramifiedClosure F) G) ≤ P.parahoricAt x' := by
  obtain ⟨v, hreg, hbound⟩ := L.exists_regular_vadd x r hr
  refine ⟨AffineRootSystem.facet P.affineRoots
      ((Submodule.Quotient.mk v : TranslationSpace P.i) +ᵥ x),
    (Submodule.Quotient.mk v : TranslationSpace P.i) +ᵥ x, ⟨_, hreg, rfl⟩,
    AffineRootSystem.mem_facet_self _ _, ?_⟩
  rw [← L.comap_moyPrasad_zero hP]
  exact Subgroup.comap_mono (L.minimalCongruentMoyPrasad_le_moyPrasad_zero_vadd x v r hbound)

end ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

end Langlands.Geometry.Building
