import Langlands.Covering.KazhdanPatterson.KPLatticeHeightWeight
import Langlands.BaseChange.WeylHaarScaling

/-! # Projected heights on block parabolics in arbitrary order -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.KazhdanPatterson.KPLeviClass

open GeneralLinear (BlockShape)
open GeneralLinearGroup (integralSubgroup)
open ProjectedVolume Chambers MeasureTheory BaseChange
open scoped Classical _root_.Matrix
open private integral_box from Langlands.Covering.KazhdanPatterson.KPLatticeHeightWeight

variable {r : ℕ} (B : BlockShape (r+1))
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local notation "I" => Fin B.length
local notation "J" => Fin (r+1)
local notation "G" => GeneralLinear (r+1) F
local notation "K" => integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F)
local notation "L" => Set.univ.pi (fun _ : Fin (r+1) => (FML.ringOfIntegers F : Set F))

attribute [local instance] HarmonicAnalysis.GeneralLocalField.secondCountableTopology
  HarmonicAnalysis.GeneralLocalField.pseudoMetrizableSpace HarmonicAnalysis.GeneralLocalField.t2Space
  meas bs

/-- Block upper triangularity in the order specified by the position map `e`. -/
def InChamber (e : Equiv.Perm I) (p : G) : Prop :=
  ∀ i j : I, ∀ a b, e j < e i → p (B.index i a) (B.index j b) = 0

/-- The diagonal block at the original label `i`. -/
def diagonalAt (p : G) (i : I) : Matrix (Fin (B.size i)) (Fin (B.size i)) F :=
  p.val.submatrix (B.index i) (B.index i)

private def keepRows (s : Finset I) (p : G) : Matrix J J F :=
  Matrix.of fun i j => if i ∈ rows B s then p i j else (1 : Matrix J J F) i j

variable {B} {e : Equiv.Perm (Fin B.length)} {p : GeneralLinear (r+1) F}

section Algebra
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem det_keepRows (hp : InChamber B e p) (s : Finset I) :
    (keepRows B s p).det = ∏ i ∈ s, (diagonalAt B p i).det := by
  let M := (keepRows B s p).submatrix B.indexEquiv B.indexEquiv
  have hM : M.BlockTriangular (fun x => e x.1) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ hij
    change e j < e i at hij
    have hne : B.indexEquiv ⟨i,a⟩ ≠ B.indexEquiv ⟨j,b⟩ := by
      intro h
      exact hij.ne (congrArg (fun z => e z.1) (B.indexEquiv.injective h).symm)
    simp only [M, Matrix.submatrix_apply, keepRows, Matrix.of_apply, Matrix.one_apply,
      ite_eq_right hne, show p (B.indexEquiv ⟨i,a⟩) (B.indexEquiv ⟨j,b⟩) = 0 from hp i j a b hij,
      ite_self]
  rw [← Matrix.det_submatrix_equiv_self B.indexEquiv, hM.det_fintype, ← Equiv.prod_comp e]
  rw [← Fintype.prod_ite_mem s (fun i => (diagonalAt B p i).det)]
  refine Finset.prod_congr rfl fun i _ => ?_
  let d : Fin (B.size i) ≃ {a : B.Index // e a.1 = e i} :=
    Equiv.ofBijective (fun a => ⟨⟨i,a⟩,rfl⟩) (by
      constructor
      · intro a b h
        exact (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2 |> eq_of_heq
      · rintro ⟨⟨j,a⟩,h⟩
        have hji : j = i := e.injective h
        subst j
        exact ⟨a,rfl⟩)
  rw [← Matrix.det_submatrix_equiv_self d]
  have he (a : Fin (B.size i)) : B.indexEquiv ⟨i,a⟩ ∈ rows B s ↔ i ∈ s := by
    simp [rows,BlockShape.coordinateBlock]
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi]
    congr 1
    ext a b
    exact ite_eq_left ((he a).mpr hi)
  · rw [ite_eq_right hi, ← Matrix.det_one (n := Fin (B.size i)) (R := F)]
    congr 1
    ext a b
    change (if B.indexEquiv ⟨i,a⟩ ∈ rows B s then _ else
      (1 : Matrix J J F) (B.index i a) (B.index i b)) = _
    rw [ite_eq_right (mt (he a).mp hi), Matrix.one_apply, Matrix.one_apply]
    simp

theorem InChamber.det_ne_zero (hp : InChamber B e p) (i : I) : (diagonalAt B p i).det ≠ 0 := by
  have he : keepRows B Finset.univ p = p.val := by ext; simp [keepRows, rows]
  have hn := (Matrix.isUnit_iff_isUnit_det p.val).mp p.isUnit
  have hm : ∏ j, (diagonalAt B p j).det ≠ 0 := by
    rw [← det_keepRows hp, he]
    exact hn.ne_zero
  exact Finset.prod_ne_zero_iff.mp hm i (Finset.mem_univ _)

private theorem row_closed (hp : InChamber B e p) {s : Finset I}
    (hs : ∀ i ∈ s, ∀ j, e i ≤ e j → j ∈ s) {i j : J} (hi : i ∈ rows B s)
    (hij : p i j ≠ 0) : j ∈ rows B s := by
  obtain ⟨⟨a,x⟩,rfl⟩ := B.indexEquiv.surjective i
  obtain ⟨⟨b,y⟩,rfl⟩ := B.indexEquiv.surjective j
  simp only [rows, Set.mem_preimage,BlockShape.coordinateBlock,Equiv.symm_apply_apply,
    Finset.mem_coe] at hi ⊢
  exact hs a hi b (le_of_not_gt (fun h => hij (hp a b x y h)))

end Algebra

private theorem projected_image (hp : InChamber B e p) {s : Finset I}
    (hs : ∀ i ∈ s, ∀ j, e i ≤ e j → j ∈ s) :
    mix (rows B s) (columnAction p '' L) (L) = Matrix.toLin' (keepRows B s p) '' L := by
  have hrow (v : J → F) (i : J) : Matrix.toLin' (keepRows B s p) v i =
      splice (rows B s) (columnAction p v) v i := by
    by_cases hi : i ∈ rows B s
    · simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, keepRows, Matrix.of_apply,
        splice, ite_eq_left hi]
      rfl
    · simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, keepRows, Matrix.of_apply,
        splice, ite_eq_right hi]
      exact congrFun (Matrix.one_mulVec v) i
  ext w
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,y,hy,rfl⟩
    refine ⟨splice (rows B s) x y, ?_, ?_⟩
    · intro i h
      by_cases hi : i ∈ rows B s
      · simpa only [splice, ite_eq_left hi] using hx i h
      · simpa only [splice, ite_eq_right hi] using hy i h
    ext i
    rw [hrow]
    by_cases hi : i ∈ rows B s
    · simp only [splice,ite_eq_left hi]
      change (∑ j, p i j * (if j ∈ rows B s then x j else y j)) = ∑ j, p i j * x j
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : p i j = 0
      · rw [h,zero_mul,zero_mul]
      rw [ite_eq_left (row_closed hp hs hi h)]
    · simp [splice,hi]
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,v,hv,(funext (hrow v)).symm⟩

private theorem log_image (M : Matrix J J F) (hM : M.det ≠ 0) :
    Real.log (Measure.addHaar.real (M.toLin' '' L)) - Real.log (Measure.addHaar.real (L)) =
      Real.log (LocalField.residueNormalizedAbsoluteValue F M.det) := by
  let μ : Measure (J → F) := Measure.addHaar
  let χ := residueAbsoluteNNReal F
  have hχ : χ M.det ≠ 0 := (map_ne_zero χ).mpr hM
  have hmap := HarmonicAnalysis.haarMeasure_map_matrix Measure.addHaar χ
    (map_mul_residueAbsolute F Measure.addHaar) μ hM
  have hinj : Function.Injective M.toLin' := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hM))
  have hL := integral_box (F := F) (r := r)
  have hc := LinearMap.continuous_on_pi M.toLin'
  have hs := (hL.1.image hc).measurableSet
  have he : χ M.det • μ L = μ (M.toLin' '' L) := by
    have he := Measure.map_apply (μ := μ) hc.measurable hs
    rw [Set.preimage_image_eq _ hinj, hmap, Measure.smul_apply] at he
    rw [← he, smul_smul, mul_inv_cancel₀ hχ, one_smul]
  have hL' : μ.real L ≠ 0 := (ENNReal.toReal_pos (hL.2.1.measure_pos μ hL.2.2).ne'
    hL.1.measure_lt_top.ne).ne'
  change Real.log (μ.real (M.toLin' '' L)) - Real.log (μ.real L) = Real.log (χ M.det)
  rw [Measure.real, ← he, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
  change Real.log ((χ M.det : ℝ) * μ.real L) - _ = _
  rw [Real.log_mul (by exact_mod_cast hχ) hL', add_sub_cancel_right]

/-- The height of a final segment is the log absolute determinant of the
corresponding Levi factor. -/
theorem InChamber.latticeHeight_eq (hp : InChamber B e p) {s : Finset I}
    (hs : ∀ i ∈ s, ∀ j, e i ≤ e j → j ∈ s) :
    latticeHeight B p s = ∑ i ∈ s, Real.log (LocalField.residueNormalizedAbsoluteValue F
      (diagonalAt B p i).det) := by
  have hn : (keepRows B s p).det ≠ 0 := by
    rw [det_keepRows hp]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hp.det_ne_zero i
  rw [latticeHeight, relative, projected_image hp hs, log_image _ hn, det_keepRows hp, map_prod]
  exact Real.log_prod fun i _ => (LocalField.residueNormalizedAbsoluteValue F).ne_zero
    (hp.det_ne_zero i)

end Langlands.KazhdanPatterson.KPLeviClass
