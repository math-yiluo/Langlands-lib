import Langlands.Endoscopy.Generic.UnitaryOrbit
import Langlands.Endoscopy.Generic.UnitaryLowerRankProof
import Langlands.Endoscopy.Generic.TraceStabilizerUnimodularProof
import Langlands.Endoscopy.Generic.TraceModulusProof
import Langlands.Endoscopy.Generic.SkewConjugationProof
import Langlands.Analysis.UltrametricMatrixPower

/-! # Trace and Cayley charts over a quadratic local field -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter _root_.Topology MulAction UnitaryRegular QuasiSplitUnitary Tempered.TraceCartan
open scoped _root_.Matrix _root_.Matrix.Norms.Elementwise
open UnitaryLowerRank

section
variable {F : Type} [NontriviallyNormedField F] {E : Type} [NontriviallyNormedField E]
  [IsUltrametricDist E] [NormedAlgebra F E] {n : ℕ}
attribute [local instance] UltrametricMatrix.isUltrametricDist

private local instance supRing : NormedRing (Matrix (Fin n) (Fin n) E) :=
  { (Matrix.normedAddCommGroup : NormedAddCommGroup (Matrix (Fin n) (Fin n) E)),
    (inferInstance : Ring (Matrix (Fin n) (Fin n) E)) with norm_mul_le := UltrametricMatrix.norm_mul_le }

private local instance supAlgebra : NormedAlgebra F (Matrix (Fin n) (Fin n) E) :=
  { (inferInstance : Algebra F (Matrix (Fin n) (Fin n) E)) with norm_smul_le := fun c X => (norm_smul c X).le }

private local instance supComplete [CompleteSpace E] :
    @CompleteSpace (Matrix (Fin n) (Fin n) E) supRing.toUniformSpace :=
  inferInstanceAs (CompleteSpace (Fin n → Fin n → E))

theorem unitaryOrbit : UnitaryOrbitStatement := by
  intro F _ _ _ _ _ a _ n G _ _ _ _ x H
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  let := LocalField.FiniteExtension.normedField F (Extension a)
  let := LocalField.FiniteExtension.normedAlgebra F (Extension a)
  let := LocalField.FiniteExtension.ultrametric F (Extension a)
  let : CompleteSpace (Extension a) := FiniteDimensional.complete F (Extension a)
  let := unitaryAdjoint a n
  let V := lieSpace a n
  let ρ : G →* Mat a n := (Units.coeHom _).comp G.subtype
  have hin : IsEmbedding ρ := Units.isOpenEmbedding_val.isEmbedding.comp IsEmbedding.subtypeVal
  have hsG (z : Mat a n) (hz : zᴴ * J a n * z = J a n) (hu : IsUnit z) : z ∈ Set.range ρ :=
    ⟨⟨hu.unit, (unitary_mem a n _).mpr hz⟩, rfl⟩
  have hloc : ∀ᶠ z : Mat a n in 𝓝 1, z ∈ Set.range ρ ↔ zᴴ * J a n * z = J a n := by
    filter_upwards [Units.isOpen.mem_nhds (show IsUnit (1 : Mat a n) from isUnit_one)] with z hz
    constructor
    · rintro ⟨g,rfl⟩
      exact (unitary_mem a n _).mp g.property
    · exact fun h => hsG z h hz
  have hc (u v : Mat a n) : trace a n (u * v) = trace a n (v * u) := by
    change (Matrix.trace (u * v)).re = (Matrix.trace (v * u)).re
    rw [Matrix.trace_mul_comm]
  have ht (u : Mat a n) : trace a n (sigma a n u) = trace a n u := by
    change (Matrix.trace uᴴ).re = (Matrix.trace u).re
    rw [Matrix.trace_conjTranspose]
    simp
  have ha (g : G) (y : V) : (g • y).val = g.val.val * y.val * (g.val⁻¹).val := rfl
  let : DistribMulAction G V :=
    { (inferInstance : MulAction G V) with
      smul_zero := fun g => Subtype.ext (by rw [ha]; simp)
      smul_add := fun g y z => Subtype.ext (by simp only [ha, Submodule.coe_add, mul_add, add_mul]) }
  let : SMulCommClass G F V := ⟨fun g c y => Subtype.ext (by
    simp only [ha, Submodule.coe_smul_of_tower, mul_smul_comm, smul_mul_assoc])⟩
  have hi (z) : z ∈ Set.range V.subtype ↔ sigma a n z * J a n + J a n * z = 0 := by
    change z ∈ LinearMap.range V.subtype ↔ _
    rw [Submodule.range_subtype]
    rfl
  have he (g : G) (y : V) : V.subtype (g • y) * ρ g = ρ g * V.subtype y := by
    change (g • y).val * g.val.val = g.val.val * y.val
    rw [ha, mul_assoc, Units.inv_mul, mul_one]
  constructor
  · intro _ _ _ dh _
    exact traceStabilizerUnimodular (J a n) (sigma a n).toAddMonoidHom ρ V.subtype (trace a n) x
      (gram_unit a n) Matrix.conjTranspose_one Matrix.conjTranspose_mul
      Matrix.conjTranspose_conjTranspose (gram_sign a n) hc ht (trace_separates a n)
      hin V.subtype_injective hloc hi he dh
  intro hx
  refine traceModulus (J a n) (sigma a n).toAddMonoidHom ρ V.subtype (trace a n) x
    (gram_unit a n) Matrix.conjTranspose_one Matrix.conjTranspose_mul
    Matrix.conjTranspose_conjTranspose (gram_sign a n) hc ht (trace_separates a n)
    hin V.subtype_injective hloc hi he ?_
  have hz (u : Mat a n) (h : IsNilpotent u) : trace a n u = 0 := by
    change (Matrix.trace u).re = 0
    rw [(Matrix.isNilpotent_trace_of_isNilpotent h).eq_zero]
    rfl
  have hu (u : Mat a n) (h : IsNilpotent (u - 1)) (heq : sigma a n u * J a n * u = J a n) :
      u ∈ Set.range ρ := hsG u heq (by simpa using h.isUnit_add_one)
  intro t
  obtain ⟨g,hg⟩ := skewConjugation (J a n) (sigma a n) (trace a n) ρ (gram_unit a n)
    Matrix.conjTranspose_one Matrix.conjTranspose_mul Matrix.conjTranspose_conjTranspose
    (gram_sign a n) hc hz (trace_separates a n) hu x.val hx x.property t
  refine ⟨g, Subtype.ext ?_⟩
  rw [ha]
  change ρ g * x.val * (g.val⁻¹).val = (t : F) ^ 2 • x.val
  rw [hg, mul_assoc]
  change _ * (g.val.val * (g.val⁻¹).val) = _
  rw [Units.mul_inv, mul_one]

end
end Langlands.Endoscopy.Generic
