import Langlands.Endoscopy.Weighted.FacetPairedMoveAll
import Langlands.Endoscopy.Weighted.FacetMotionBridge

/-! # Rational motion from partner moves -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- Partner moves at all positions and depths give rational motion with common grade
isomorphisms: apply them to a chart and its trivial recharting. -/
theorem facetMotion_of_pairedMoveAll (hM : FacetPairedMoveAllStatement.{i,x,y,r,u,u'}) :
    FacetMotionStatement.{i,x,y,r,u,u'} := by
  intro D R k _ _ N hp hr F _ _ _ _ L _ _ _ _ A B P A' B' Q C E f b U W t hCW hEW hC hE
    v w hv hw hex
  obtain ⟨g₀, hg₀⟩ := hex
  obtain ⟨n, n', hn, hn', hlead⟩ := hM hp hr W t hCW hEW hC hE (Set.Subset.refl R)
    (𝟙 C.G) (𝟙 E.G) C.restricts_refl E.restricts_refl 1 1 (C.pairedTransporters_one E) t
    (hC.rechart_of_eq_one (Category.comp_id _)) (hE.rechart_of_eq_one (Category.comp_id _))
    f b (f.rechartOfEq (Category.comp_id _)) (b.rechartOfEq (Category.comp_id _)) v w hv hw
    ⟨g₀, (Chart.carriesTo_of_eq_one (Category.comp_id _)).mpr hg₀⟩
  have hnC : C.Carries v w n := (Chart.carriesTo_of_eq_one (Category.comp_id _)).mp hn
  have hnE : E.Carries v w n' := (Chart.carriesTo_of_eq_one (Category.comp_id _)).mp hn'
  obtain ⟨τ, hτ⟩ := f.exists_gradeEquiv_of_lattice_iff hC hC hv hw f (C.rationalAdjointEquiv n)
    (fun d X => hnC.smul_mem_lattice_iff f d X)
  refine ⟨τ, n, n', ⟨hnC, fun d X => hnC.smul_mem_lattice_iff f d X, hτ⟩,
    ⟨hnE, fun d Y => hnE.smul_mem_lattice_iff b d Y, fun d Y a hY => ?_⟩⟩
  obtain ⟨X, hX⟩ : ∃ X, f.leading v d X = a.val := by
    have ha : a.val ∈ (f.leading v d).range := by
      rw [((descent hC).2 f v d hv).2]
      exact a.property
    exact ha
  rw [← hτ d X a hX]
  set X' : f.lattice w d := ⟨n • X.val, (hnC.smul_mem_lattice_iff f d X.val).mpr X.property⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : b.lattice w d, b.leading w d Z = f.leading w d X' := by
    have h1 : f.leading w d X' ∈ t.grade w d := by
      rw [← ((descent hC).2 f w d hw).2]
      exact ⟨X', rfl⟩
    rw [← ((descent hE).2 b w d hw).2] at h1
    exact h1
  have hX'' : n⁻¹ • X'.val ∈ f.lattice v d := by
    change n⁻¹ • n • X.val ∈ f.lattice v d
    rw [inv_smul_smul]
    exact X.property
  have hZ' : n'⁻¹ • Z.val ∈ b.lattice v d :=
    (hnE.smul_mem_lattice_iff b d _).mp (by rw [smul_inv_smul]; exact Z.property)
  have e2 := hlead d X'.val Z.val X'.property Z.property hX'' hZ' hZ.symm
  have e3 : f.leading v d ⟨n⁻¹ • X'.val, hX''⟩ = f.leading v d X :=
    congrArg _ (Subtype.ext (inv_smul_smul n X.val))
  have e4 : b.leading v d (Y - ⟨n'⁻¹ • Z.val, hZ'⟩) = 0 := by
    rw [map_sub, hY, ← hX, ← e3, e2, sub_self]
  rw [Chart.Coordinates.leading_zero_iff] at e4
  have e5 : n' • Y.val - Z.val ∈ b.strict w d := by
    have h5 := (hnE.smul_mem_strict_iff b d _).mpr e4
    have e6 : n' • (Y.val - n'⁻¹ • Z.val) = n' • Y.val - Z.val := by
      have := map_sub (E.rationalAdjointEquiv n') Y.val (n'⁻¹ • Z.val)
      change n' • (Y.val - n'⁻¹ • Z.val) = n' • Y.val - n' • n'⁻¹ • Z.val at this
      rw [this, smul_inv_smul]
    rw [← e6]
    exact h5
  change _ = f.leading w d X'
  rw [← hZ, ← sub_eq_zero, ← map_sub, Chart.Coordinates.leading_zero_iff]
  exact e5

end Langlands.Endoscopy.Weighted.Facet
