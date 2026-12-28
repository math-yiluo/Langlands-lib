import Langlands.Endoscopy.LieGlobal.IntegralFourier
import Langlands.Endoscopy.LieGlobal.IntegralDualityProof
import Langlands.Endoscopy.Tempered.DualLatticeVolumeProof

/-! # The self-dual measure and integral lattice indicators -/

noncomputable section
open scoped TensorProduct

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.RankinSelbergGlobal.SchwartzBruhatProof
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe u w t s

namespace IntegralFourier

private theorem indicator {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [LocallyCompactSpace E] [SecondCountableTopology E]
    [CompactOpenExhaustion E] [MeasurableSpace E] [BorelSpace E]
    {χ : E → E → ℂ} (hχ : IsSelfDualBicharacter χ)
    (L : AddSubgroup E) (hc : IsCompact (L : Set E)) (ho : IsOpen (L : Set E))
    (hd : hχ.annihilator (L : Set E) = L) :
    let μ := selfDualMeasure χ
    let f := (L : Set E).indicator (1 : E → ℂ)
    μ.IsAddHaarMeasure ∧ μ (L : Set E) = 1 ∧
      f ∈ schwartzBruhatSubmodule E ∧ bicharacterFourier μ χ f = f := by
  let μ := selfDualMeasure χ
  let _ : μ.IsAddHaarMeasure := isAddHaarMeasure_selfDualMeasure hχ
  have hsq := Tempered.DualLatticeVolume.fourierConstant hχ μ (L := L) ho hc
  rw [hd, show bicharacterFourierConstant μ χ = 1 from
    bicharacterFourierConstant_selfDualMeasure hχ] at hsq
  have hvol : μ.real (L : Set E) = 1 := by
    apply (mul_self_eq_one_iff.mp hsq.symm).resolve_right
    exact ne_of_gt (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) measureReal_nonneg)
  refine ⟨inferInstanceAs μ.IsAddHaarMeasure, ?_,
    indicator_one_mem_schwartzBruhatSubmodule L hc ho, ?_⟩
  · change μ (L : Set E) = 1
    rw [← ENNReal.ofReal_toReal (hc.measure_lt_top (μ := μ)).ne, ← measureReal_def,
      hvol, ENNReal.ofReal_one]
  · funext y
    exact (BicharacterFourier.Internal.bicharacterFourier_indicator μ hχ L ho y).trans
      (by rw [hd, hvol, Complex.ofReal_one]; rfl)

private theorem localForm {k F : Type*} [Field k] [Field F] [Algebra k F]
    {V E : Type*} [AddCommGroup V] [Module k V] [AddCommGroup E] [Module F E]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) (a : Module.Basis ι F E)
    {B : LinearMap.BilinForm k V} {C : LinearMap.BilinForm F E}
    (hs : B.IsSymm) (hn : B.Nondegenerate)
    (h : ∀ i j, C (a i) (a j) = algebraMap k F (B (b i) (b j))) :
    C.IsSymm ∧ C.Nondegenerate := by
  classical
  constructor
  · apply LinearMap.BilinForm.isSymm_iff_flip.mpr
    apply a.ext
    intro i
    apply a.ext
    intro j
    change C (a j) (a i) = C (a i) (a j)
    rw [h, h, hs.eq (b j)]
  · have hm : C.toMatrix a = (algebraMap k F).mapMatrix (B.toMatrix b) := by
      ext i j
      exact (LinearMap.BilinForm.toMatrix_apply a C i j).trans
        ((h i j).trans (congrArg (algebraMap k F)
          (LinearMap.BilinForm.toMatrix_apply b B i j).symm))
    apply (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero a).mpr
    rw [hm, ← RingHom.map_det]
    exact (map_ne_zero (algebraMap k F)).mpr
      ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hn)

end IntegralFourier

open IntegralFourier in
theorem integralFourier : IntegralFourierStatement.{u,w,t,s} := by
  intro k _ _ ψ hψ V _ _ ι _ b B hs hn
  filter_upwards [integralDuality.{u,w,t,s} ψ hψ b B hn] with v hv
  intro E addE modE topE mtE _ _ e C hC
  let _ : ValuativeRel (FiniteCompletion k v) := (CompletionPadic.topologicalData v).valuativeRel
  let _ : IsNonarchimedeanLocalField (FiniteCompletion k v) :=
    (CompletionPadic.topologicalData v).localField
  let a := (b.baseChange (FiniteCompletion k v)).map e
  let fd : FiniteDimensional (FiniteCompletion k v) E := Module.Finite.of_basis a
  let _ : IsFiniteDimensionalOverLocalField (FiniteCompletion k v) E :=
    ⟨inferInstance, inferInstance⟩
  let _ := IsModuleTopology.isTopologicalAddGroup (FiniteCompletion k v) E
  obtain ⟨hs', hn'⟩ := localForm b a (C := C) hs hn (by
    intro i j
    simp only [a, Module.Basis.map_apply, Module.Basis.baseChange_apply, hC])
  have hχ := @isSelfDualBicharacter_pairingCharacter (FiniteCompletion k v) _
    (CompletionPadic.topologicalData v).valuativeRel _
    (CompletionPadic.topologicalData v).localField E addE modE fd topE mtE
    (localComponent ψ hψ v) C hs' hn'
  let L : AddSubgroup E := {
    carrier := {x | ∀ i, a.repr x i ∈ v.adicCompletionIntegers k}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy i
      rw [map_add, Finsupp.add_apply]
      exact add_mem (hx i) (hy i)
    neg_mem' := by
      intro x hx i
      rw [map_neg, Finsupp.neg_apply]
      exact neg_mem (hx i) }
  obtain ⟨hc, ho, hd⟩ := hv e C hC
  apply indicator hχ L hc ho
  exact AddSubgroup.ext fun y => hd y

end Langlands.Endoscopy.LieGlobal
