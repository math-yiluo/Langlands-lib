import Langlands.Endoscopy.Generic.SplitStabilizerUnimodular
import Langlands.Endoscopy.Generic.TraceStabilizerUnimodularProof
import Langlands.Endoscopy.Generic.SplitNilpotentProof

/-! # Right invariance on matrix stabilizers -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open scoped _root_.Matrix _root_.Matrix.Norms.Elementwise
open Filter _root_.Topology MulAction MeasureTheory
namespace MatrixStabilizer

-- The determinant argument and the sup norm are those of MatrixModulusProof.
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem det_near_one {F : Type} [Field F] [CharZero F] [TopologicalSpace F]
    [IsTopologicalRing F] [T2Space F] {b : Matrix ι ι F} (hb : IsUnit b) :
    ∀ᶠ z : Matrix ι ι F in 𝓝 1, zᵀ * b * z = b → z.det = 1 := by
  have he : ∀ᶠ z : Matrix ι ι F in 𝓝 1, z.det ≠ -1 :=
    continuous_id.matrix_det.continuousAt.eventually_ne (by simp; norm_num)
  filter_upwards [he] with z hz h
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm] at hd
  have hh : z.det * z.det = 1 := mul_right_cancel₀
    ((Matrix.isUnit_iff_isUnit_det b).mp hb).ne_zero (hd.trans (one_mul _).symm)
  exact (sq_eq_one_iff.mp ((pow_two z.det).trans hh)).resolve_right hz

section Normed
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
attribute [local instance] UltrametricMatrix.isUltrametricDist

private local instance supRing : NormedRing (Matrix ι ι F) :=
  { (Matrix.normedAddCommGroup : NormedAddCommGroup (Matrix ι ι F)),
    (inferInstance : Ring (Matrix ι ι F)) with norm_mul_le := UltrametricMatrix.norm_mul_le }

private local instance supAlgebra : NormedAlgebra F (Matrix ι ι F) :=
  { (inferInstance : Algebra F (Matrix ι ι F)) with norm_smul_le := fun c X => (norm_smul c X).le }

private local instance supComplete [CompleteSpace F] :
    @CompleteSpace (Matrix ι ι F) supRing.toUniformSpace :=
  inferInstanceAs (CompleteSpace (ι → ι → F))

private theorem unimodular [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (b : Matrix ι ι F) (G : Subgroup (Matrix ι ι F)ˣ) (V : Submodule F (Matrix ι ι F))
    [SecondCountableTopology G]
    [MulAction G V] (hb : IsUnit b) (hs : bᵀ = b ∨ bᵀ = -b)
    (hG : ∀ g ∈ G, g.valᵀ * b * g.val = b)
    (hG' : ∀ g : (Matrix ι ι F)ˣ, g.valᵀ * b * g.val = b → g.val.det = 1 → g ∈ G)
    (hV : ∀ y, y ∈ V ↔ yᵀ * b + b * y = 0)
    (ha : ∀ (g : G) (y : V), (g • y).val = g.val.val * y.val * (g.val⁻¹).val)
    (x : V) :
    let H := stabilizer G x
    ∀ [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
      (dh : Measure H) [dh.IsHaarMeasure], dh.IsMulRightInvariant := by
  intro H _ _ _ dh _
  let ρ : G →* Matrix ι ι F := (Units.coeHom _).comp G.subtype
  let σ := (Matrix.transposeLinearEquiv ι ι F F).toLinearMap
  let tr := Matrix.traceLinearMap ι F F
  have hin : IsEmbedding ρ := Units.isOpenEmbedding_val.isEmbedding.comp IsEmbedding.subtypeVal
  have hsG (z : Matrix ι ι F) (hz : zᵀ * b * z = b) (hd : z.det = 1) : z ∈ Set.range ρ := by
    have hu := (Matrix.isUnit_iff_isUnit_det z).mpr (hd.symm ▸ isUnit_one)
    exact ⟨⟨hu.unit, hG' _ hz hd⟩, rfl⟩
  have hloc : ∀ᶠ z : Matrix ι ι F in 𝓝 1, z ∈ Set.range ρ ↔ zᵀ * b * z = b := by
    filter_upwards [det_near_one hb] with z hz
    constructor
    · rintro ⟨g, rfl⟩
      exact hG g.val g.property
    · exact fun h => hsG z h (hz h)
  have htr (a : Matrix ι ι F) (h : ∀ c : Matrix ι ι F, tr (a * c) = 0) : a = 0 := by
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro c
    rw [zero_mul, Matrix.trace_zero]
    exact h c
  let _ : DistribMulAction G V :=
    { (inferInstance : MulAction G V) with
      smul_zero := fun g => Subtype.ext (by rw [ha]; simp)
      smul_add := fun g y z => Subtype.ext (by simp only [ha, Submodule.coe_add, mul_add, add_mul]) }
  let _ : SMulCommClass G F V := ⟨fun g c y => Subtype.ext (by
    simp only [ha, Submodule.coe_smul_of_tower, mul_smul_comm, smul_mul_assoc])⟩
  refine traceStabilizerUnimodular b σ.toAddMonoidHom ρ V.subtype tr x hb Matrix.transpose_one
    Matrix.transpose_mul Matrix.transpose_transpose hs Matrix.trace_mul_comm
    Matrix.trace_transpose htr hin V.subtype_injective hloc ?_ ?_ dh
  · intro z
    change z ∈ LinearMap.range V.subtype ↔ _
    rw [Submodule.range_subtype]
    exact hV z
  · intro g y
    change (g • y).val * g.val.val = g.val.val * y.val
    rw [ha, mul_assoc, Units.inv_mul, mul_one]

end Normed
end MatrixStabilizer

/-- Intermediate matrix groups between the determinant-one and full
isometry groups have unimodular stabilizers for the action on skew matrices. -/
theorem matrixStabilizerUnimodular {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Matrix ι ι F) (G : Subgroup (Matrix ι ι F)ˣ) (V : Submodule F (Matrix ι ι F))
    [SecondCountableTopology G]
    [MulAction G V] (hb : IsUnit b) (hs : bᵀ = b ∨ bᵀ = -b)
    (hG : ∀ g ∈ G, g.valᵀ * b * g.val = b)
    (hG' : ∀ g : (Matrix ι ι F)ˣ, g.valᵀ * b * g.val = b → g.val.det = 1 → g ∈ G)
    (hV : ∀ y, y ∈ V ↔ yᵀ * b + b * y = 0)
    (ha : ∀ (g : G) (y : V), (g • y).val = g.val.val * y.val * (g.val⁻¹).val)
    (x : V) :
    let H := stabilizer G x
    ∀ [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
      (dh : Measure H) [dh.IsHaarMeasure], dh.IsMulRightInvariant := by
  intro H _ _ _ dh _
  let _ := LocalGalois.localNormedField F
  let _ := LocalGalois.localNormedField_ultrametric F
  exact MatrixStabilizer.unimodular b G V hb hs hG hG' hV ha x dh

open SplitBC

theorem splitStabilizerUnimodular : SplitStabilizerUnimodularStatement := by
  intro F _ _ _ _ _ b n G _ _ _ _ x H _ _ _ dh _
  let _ := adjointAction b n F
  refine matrixStabilizerUnimodular (gram b n F) G (lieSpace b n F) ?_ (split_gram_transpose F b n)
    (fun _ h => h.1) ?_ (fun _ => Iff.rfl) (fun _ _ => rfl) x dh
  · rw [← coe_gramUnit]
    exact (gramUnit b n F).isUnit
  · intro g hg hd
    refine ⟨hg, ?_⟩
    split
    · change GeneralLinear.determinant g = 1
      apply Units.ext
      exact hd
    · exact Subgroup.mem_top _

end Langlands.Endoscopy.Generic
