import Langlands.Endoscopy.Generic.SignedOrbitModulus
import Langlands.Endoscopy.Generic.SignedTraceProof
import Langlands.Endoscopy.Generic.TraceStabilizerUnimodularProof
import Langlands.Endoscopy.Generic.TraceModulusProof
import Langlands.Endoscopy.Generic.SkewConjugationProof
import Langlands.Endoscopy.Generic.OrbitScalingProof
import Langlands.Endoscopy.Generic.QuotientOrbitsProof
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # Stabilizers, support and square dilation in the fixed Lie algebra -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Tempered MulAction Filter _root_.Topology
open scoped _root_.Matrix.Norms.Operator
universe h

set_option maxHeartbeats 1000000 in
/-- Stabilizers in the signed fixed group are unimodular; for nilpotent points the
quotient orbital distributions are supported on the orbit closure and are square
homogeneous of the commutator rank. -/
theorem signedOrbitModulus : SignedOrbitModulusStatement.{h} := by
  intro F _ _ _ _ E _ _ _ _ T _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _ σ hσ n ι i he hfix hi hr ha
  let N := Matrix (Fin n) (Fin n) E
  let _ : FiniteDimensional F N := FiniteDimensional.trans F E N
  have : @CompleteSpace N (inferInstance : NormedRing N).toUniformSpace :=
    FiniteDimensional.complete F N
  let ρ : H →* N := (Units.coeHom N).comp ι
  let S := signedAdjoint σ n
  let B := signedTraceForm F E n
  let tr : N →ₗ[F] F := B 1
  obtain ⟨h1,hm,hI,-,htw,-,hn,hiso,-⟩ := signedTrace σ hσ n
  have htr (u : N) : tr u = Algebra.trace F E (Matrix.trace u) := by
    change Algebra.trace F E (Matrix.trace (1 * u)) = _
    rw [one_mul]
  have hc (u v : N) : tr (u * v) = tr (v * u) := by rw [htr, htr, Matrix.trace_mul_comm]
  have ht (u : N) : tr (S u) = tr u := by
    have h := hiso 1 u
    rw [h1] at h
    exact h
  have hsep (u : N) (hu : ∀ v, tr (u * v) = 0) : u = 0 := by
    apply hn.1
    intro v
    exact (htr _).symm.trans (hu v)
  have hρ : IsEmbedding ρ := Units.isOpenEmbedding_val.isEmbedding.comp he
  have hgroup (u : Nˣ) : S u.val * 1 * u.val = 1 ↔ ∃ j, ι j = u := by
    rw [← hfix, mul_one]
    change signedAdjoint σ n u.val * u.val = 1 ↔ _
    rw [htw, ← Units.val_mul, ← Units.val_one, Units.val_inj, inv_mul_eq_one]
  have hrho (u : N) (hu : IsUnit u) (hsu : S u * 1 * u = 1) : u ∈ Set.range ρ := by
    obtain ⟨g,rfl⟩ := hu
    obtain ⟨j,hj⟩ := (hgroup g).mp hsu
    exact ⟨j,congrArg Units.val hj⟩
  have hloc : ∀ᶠ u : N in 𝓝 1, u ∈ Set.range ρ ↔ S u * 1 * u = 1 := by
    filter_upwards [Units.isOpen.mem_nhds (show IsUnit (1 : N) from isUnit_one)] with u hu
    refine ⟨?_,hrho u hu⟩
    rintro ⟨j,rfl⟩
    exact (hgroup (ι j)).mpr ⟨j,rfl⟩
  have hlin (u : N) : u ∈ Set.range i ↔ S u * 1 + 1 * u = 0 := by
    rw [mul_one, one_mul, ← eq_neg_iff_add_eq_zero]
    exact hr u
  have heq (j : H) (v : T) : i (j • v) * ρ j = ρ j * i v := by
    change i (j • v) * (ι j).val = (ι j).val * i v
    rw [ha, mul_assoc, Units.inv_mul, mul_one]
  have hcont : ContinuousSMul H T := by
    constructor
    apply hi.continuous_iff.mpr
    change Continuous (fun p : H × T => i (p.1 • p.2))
    simp only [ha]
    exact (((Units.continuous_val.comp he.continuous).comp continuous_fst).mul
      (hi.continuous.comp continuous_snd)).mul
        (Units.continuous_val.comp (he.continuous.comp continuous_fst).inv)
  let _ : DistribMulAction H T :=
    { (inferInstance : MulAction H T) with
      smul_zero := fun j => hi.injective (by rw [ha]; simp)
      smul_add := fun j v w => hi.injective (by simp only [ha, map_add, mul_add, add_mul]) }
  let _ : SMulCommClass H F T := ⟨fun j c v => hi.injective (by
    simp only [ha, map_smul, mul_smul_comm, smul_mul_assoc])⟩
  refine ⟨hcont,?_⟩
  intro x K m
  refine ⟨?_,?_,?_⟩
  · intro d hd
    have h : (LinearMap.mulLeft F (i x) - LinearMap.mulRight F (i x)).comp i =
        i.comp d := LinearMap.ext fun v => (hd v).symm
    unfold m signedOrbitDimension
    rw [h, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective i hi.injective (LinearMap.range d)).finrank_eq
  · intro _ _ _ ds _
    exact traceStabilizerUnimodular 1 S.toAddMonoidHom ρ i tr x isUnit_one h1 hm hI (.inl h1)
      hc ht hsep hρ hi.injective hloc hlin heq ds
  intro hx
  have hmod : OrbitModulus F H x m := by
    refine traceModulus 1 S.toAddMonoidHom ρ i tr x isUnit_one h1 hm hI (.inl h1)
      hc ht hsep hρ hi.injective hloc hlin heq ?_
    have hz (u : N) (hu : IsNilpotent u) : tr u = 0 := by
      rw [htr, (Matrix.isNilpotent_trace_of_isNilpotent hu).eq_zero, map_zero]
    have hu (u : N) (h : IsNilpotent (u - 1)) : S u * 1 * u = 1 → u ∈ Set.range ρ :=
      hrho u (by simpa using h.isUnit_add_one)
    intro t
    obtain ⟨j,hj⟩ := skewConjugation 1 S tr ρ isUnit_one h1 hm hI (.inl h1) hc hz hsep hu
      (i x) hx ((hlin _).mp ⟨x,rfl⟩) t
    refine ⟨j,hi.injective ?_⟩
    apply (ι j).mul_left_inj.mp
    rw [Units.smul_def, Units.val_pow_eq_pow_val, map_smul i ((t : F) ^ 2) x]
    exact (heq j x).trans hj
  refine ⟨hmod,?_⟩
  intro μ _ D hq
  let _ := locallyCompactSpace_of_finiteDimensional F T
  let _ := secondCountableTopology_of_finiteDimensional F T
  let _ := compactOpenExhaustion_of_finiteDimensional F T
  exact ⟨hq.descend.1.1,orbitScaling x D m hq hmod⟩

end Langlands.Endoscopy.Generic
