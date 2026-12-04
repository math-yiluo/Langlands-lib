import Langlands.Geometry.Building.Admissible.UnramifiedEnlargedRootMetric
import Langlands.Geometry.Building.Admissible.UnramifiedTorusChart
import Langlands.Geometry.Building.IntegerAffineRootFibreInfinitude
import Langlands.Geometry.Building.IntegerValuationChamberBounded

/-! # Isometric translations on the split-torus locus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.BruhatTits Langlands.Geometry.Building.IntegerValuation
open Langlands.LocalGalois.Separable Langlands.Geometry.Metric.KP

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.Geometry.Building

open IntegerValuationBuildingData

private theorem cocharacter_smul_enlargedChart {k : Type u} [Field k]
    {v : Valuation k (WithZero (Multiplicative ℤ))}
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
    (C : IntegerValuationBuildingData v H) (h : rationalPoints H) (t : kˣ)
    (ht : order v t = 1) (ν : cocharacterLattice C.S) (a : C.EnlargedApartment) :
    (h * rationalPoints.map C.i (CocharacterUniformizer.cocharacterPoints k C.S ν t) * h⁻¹) •
        C.enlargedTranslatedApartmentMap h a =
      C.enlargedTranslatedApartmentMap h (C.enlargedTranslation ((-1 : ℝ) ⊗ₜ[ℤ] ν) +ᵥ a) := by
  let s := CocharacterUniformizer.cocharacterPoints k C.S ν t
  let w := C.enlargedTranslation ((-1 : ℝ) ⊗ₜ[ℤ] ν)
  change (h * rationalPoints.map C.i s * h⁻¹) •
      (h • ((C.apartmentMap a.1, a.2) : C.EnlargedBuilding)) =
    h • ((C.apartmentMap (w +ᵥ a).1, (w +ᵥ a).2) : C.EnlargedBuilding)
  simp only [mul_smul, inv_smul_smul]
  apply congrArg (h • ·)
  apply Prod.ext
  · change rationalPoints.map C.i s • C.apartmentMap a.1 =
      C.apartmentMap ((Submodule.Quotient.mk ((-1 : ℝ) ⊗ₜ[ℤ] ν) : TranslationSpace C.i) +ᵥ a.1)
    have hp : rationalPoints.map C.i s =
        rationalPoints.map C.centralizer.j (C.cocharacterCentralizerPoint ν t) := by
      calc
        _ = rationalPoints.map (C.centralizer.s ≫ C.centralizer.j) s :=
          congrArg (fun f : C.S.toGrp ⟶ H => rationalPoints.map f s) C.centralizer.comp_eq.symm
        _ = _ := by
          simp only [cocharacterCentralizerPoint, rationalPoints.map_apply, Grp.comp_hom_hom,
            Category.assoc, s]
    rw [hp, C.centralizer_smul_apartmentMap, C.translation_cocharacterCentralizerPoint, ht]
  · change rationalPoints.map C.i s • a.2 = w.2 + a.2
    apply (EnlargedCentral.equiv v H).injective
    apply AddMonoidHom.ext
    intro χ
    have hχ : (rationalCharacters.equivCharacterLattice C.S).symm
        (Cartan.characterRestriction C.i χ) = characterRestrict C.i χ := by
      simp [Cartan.characterRestriction]
    rw [EnlargedCentral.smul_apply, ← rationalCharacterEval_characterRestrict C.i]
    change EnlargedCentral.equiv v H a.2 χ -
        order v (rationalCharacterEval (characterRestrict C.i χ)
          (CocharacterUniformizer.cocharacterPoints k C.S ν t)) =
      eval C.S (Cartan.characterRestriction C.i χ) ((-1 : ℝ) ⊗ₜ[ℤ] ν) +
        EnlargedCentral.equiv v H a.2 χ
    rw [← hχ, CocharacterUniformizer.rationalCharacterEval_cocharacterPoints,
      order_zpow, ht, eval_tmul]
    ring

private theorem mem_of_convex_of_lattice {M : Type u} [AddCommGroup M]
    {s : Set (ℝ ⊗[ℤ] M)} (hs : Convex ℝ s)
    (hM : ∀ ν : M, (1 : ℝ) ⊗ₜ[ℤ] ν ∈ s) (w : ℝ ⊗[ℤ] M) : w ∈ s := by
  have hline (ν : M) (r : ℝ) : r ⊗ₜ[ℤ] ν ∈ s := by
    have hi (n : ℤ) : (n : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] ν) ∈ s := by
      simpa only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_eq_mul,
        smul_eq_mul, mul_one] using hM (n • ν)
    let n : ℤ := ⌊r⌋
    have hn : (n : ℝ) ≤ r := Int.floor_le r
    have hn' : r < (n : ℝ) + 1 := Int.lt_floor_add_one r
    have h := hs (hi n) (hi (n + 1))
      (a := 1 - (r - (n : ℝ))) (b := r - (n : ℝ))
      (by linarith) (by linarith) (by ring)
    rw [← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul']
    convert h using 1
    rw [Int.cast_add, Int.cast_one]
    module
  have hall (z : ℝ ⊗[ℤ] M) : ∀ r : ℝ, r • z ∈ s := by
    induction z using TensorProduct.inductionOn with
    | tmul a ν =>
      intro r
      simpa only [TensorProduct.smul_tmul', smul_eq_mul] using hline ν (r * a)
    | add z z' hz hz' =>
      intro r
      have h := hs (hz (2 * r)) (hz' (2 * r))
        (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (by norm_num)
      convert h using 1
      module
  simpa only [one_smul] using hall w 1

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (C : MaximalUnramified.BuildingData F H)
  {T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
  {j : T.toGrp ⟶ H}

private theorem enlargedChartTranslate_neg_tmul (h : rationalPoints H) (φ : T ⟶ C.S)
    (a : C.EnlargedApartment) (t : (inertiaFixedField F)ˣ)
    (ht : order (MaximalUnramified.valuation F) t = 1) (ν : cocharacterLattice T) :
    C.enlargedChartTranslate h φ a ((-1 : ℝ) ⊗ₜ[ℤ] ν) =
    rationalPoints.map (CommGroupScheme.groupHom φ ≫ C.i ≫ (H.innerIso h).hom)
        (CocharacterUniformizer.cocharacterPoints _ T ν t) •
      C.enlargedTranslatedApartmentMap h a := by
  have heval :
      rationalPoints.map (CommGroupScheme.groupHom φ)
        (CocharacterUniformizer.cocharacterPoints _ T ν t) =
      CocharacterUniformizer.cocharacterPoints _ C.S (ν ≫ φ) t := by
    simp only [CocharacterUniformizer.cocharacterPoints, MonoidHom.comp_apply,
      ← rationalPoints.map_comp_apply]
    rfl
  rw [enlargedChartTranslate, cocharacterMapReal_tmul, ← cocharacter_smul_enlargedChart C h t ht,
    rationalPoints.map_comp_apply, rationalPoints.map_comp_apply, heval,
    rationalPoints_map_innerIso]
  rfl

/-- Enlarged chart translations by a common split torus agree on overlapping points. -/
theorem enlargedChartTranslate_eq [MetricSpace C.EnlargedBuilding]
    (hC : C.IsEnlargedRootMetric) (hnpc : IsNonpositivelyCurved C.EnlargedBuilding)
    {h h' : rationalPoints H} {φ φ' : T ⟶ C.S} {a a' : C.EnlargedApartment}
    (hφ : CommGroupScheme.groupHom φ ≫ C.i ≫ (H.innerIso h).hom =
      CommGroupScheme.groupHom φ' ≫ C.i ≫ (H.innerIso h').hom)
    (ha : C.enlargedTranslatedApartmentMap h a = C.enlargedTranslatedApartmentMap h' a')
    (w : V T) :
    C.enlargedChartTranslate h φ a w = C.enlargedChartTranslate h' φ' a' w := by
  let s : Set (V T) :=
    {v | C.enlargedChartTranslate h φ a v = C.enlargedChartTranslate h' φ' a' v}
  have hs : Convex ℝ s := by
    intro v hv z hz l r hl hr hlr
    have he : l • v + r • z = AffineMap.lineMap v z r := by
      rw [AffineMap.lineMap_apply_module, show 1 - r = l by linarith]
    have hshift (ψ : T ⟶ C.S) (c : C.EnlargedApartment) :
        C.enlargedTranslation (cocharacterMapReal ψ (AffineMap.lineMap v z r)) +ᵥ c =
          AffineMap.lineMap (C.enlargedTranslation (cocharacterMapReal ψ v) +ᵥ c)
            (C.enlargedTranslation (cocharacterMapReal ψ z) +ᵥ c) r :=
      ((AffineEquiv.vaddConst ℝ c).toAffineMap.comp
        (C.enlargedTranslation.comp (cocharacterMapReal ψ)).toAffineMap).apply_lineMap _ _ _
    change C.enlargedChartTranslate h φ a (l • v + r • z) =
      C.enlargedChartTranslate h' φ' a' (l • v + r • z)
    rw [he, enlargedChartTranslate, enlargedChartTranslate, hshift, hshift]
    exact C.enlargedChart_lineMap_eq hC hnpc hv hz hr (by linarith)
  obtain ⟨t, ht⟩ := MaximalUnramified.exists_order_eq_one F
  have hM (ν : cocharacterLattice T) : (1 : ℝ) ⊗ₜ[ℤ] ν ∈ s := by
    have he : (1 : ℝ) ⊗ₜ[ℤ] ν = (-1 : ℝ) ⊗ₜ[ℤ] (-ν) := by
      simp only [TensorProduct.tmul_neg, TensorProduct.neg_tmul, neg_neg]
    change C.enlargedChartTranslate h φ a _ = C.enlargedChartTranslate h' φ' a' _
    rw [he, enlargedChartTranslate_neg_tmul C h φ a t ht,
      enlargedChartTranslate_neg_tmul C h' φ' a' t ht, hφ, ha]
  exact mem_of_convex_of_lattice hs hM w

private theorem exists_chartTranslate (w : V T) (y : C.enlargedTorusLocus j) :
    ∃ (z : C.EnlargedBuilding) (h : rationalPoints H) (φ : T ⟶ C.S) (a : C.EnlargedApartment),
      j = CommGroupScheme.groupHom φ ≫ C.i ≫ (H.innerIso h).hom ∧
      C.enlargedTranslatedApartmentMap h a = y.val ∧ z = C.enlargedChartTranslate h φ a w := by
  obtain ⟨h, φ, hj, a, ha⟩ := y.property
  exact ⟨_, h, φ, a, hj, ha, rfl⟩

/-- Translation by a real cocharacter direction, using an apartment containing the torus. -/
def enlargedTorusTranslate (w : V T) (y : C.enlargedTorusLocus j) : C.EnlargedBuilding :=
  (exists_chartTranslate C w y).choose

/-- Translation can be computed in any chart of the split-torus locus containing the point. -/
theorem enlargedTorusTranslate_chart [MetricSpace C.EnlargedBuilding]
    (hC : C.IsEnlargedRootMetric) (hnpc : IsNonpositivelyCurved C.EnlargedBuilding)
    {h : rationalPoints H} {φ : T ⟶ C.S} {a : C.EnlargedApartment}
    (hj : j = CommGroupScheme.groupHom φ ≫ C.i ≫ (H.innerIso h).hom)
    (w : V T) (y : C.enlargedTorusLocus j) (ha : C.enlargedTranslatedApartmentMap h a = y.val) :
    C.enlargedTorusTranslate w y = C.enlargedChartTranslate h φ a w := by
  obtain ⟨h', φ', a', hj', ha', hz⟩ := (exists_chartTranslate C w y).choose_spec
  exact hz.trans (C.enlargedChartTranslate_eq hC hnpc (hj'.symm.trans hj) (ha'.trans ha.symm) w)

/-- Each cocharacter translation is an isometry on the split-torus locus. -/
theorem isometry_enlargedTorusTranslate [MetricSpace C.EnlargedBuilding]
    (hC : C.IsEnlargedRootMetric) (hnpc : IsNonpositivelyCurved C.EnlargedBuilding)
    (hj : IsSplitSubtorus j) (w : V T) :
    Isometry (C.enlargedTorusTranslate (j := j) w) := by
  refine Isometry.of_dist_eq fun y z => ?_
  obtain ⟨h, φ, a, b, hφ, ha, hb⟩ := C.exists_common_enlargedTorusChart_of_fixed hj y.val z.val
    ((C.mem_enlargedTorusLocus_iff_fixed hj).mp y.property)
    ((C.mem_enlargedTorusLocus_iff_fixed hj).mp z.property)
  rw [C.enlargedTorusTranslate_chart hC hnpc hφ w y ha,
    C.enlargedTorusTranslate_chart hC hnpc hφ w z hb]
  change dist (C.enlargedTranslatedApartmentMap h
      (C.enlargedTranslation (cocharacterMapReal φ w) +ᵥ a))
    (C.enlargedTranslatedApartmentMap h (C.enlargedTranslation (cocharacterMapReal φ w) +ᵥ b)) =
    dist y.val z.val
  rw [C.dist_enlargedChart_vadd hC, ha, hb]

end MaximalUnramified.BuildingData
end Langlands.Geometry.Building
