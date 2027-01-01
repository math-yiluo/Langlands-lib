import Langlands.Endoscopy.Generic.WeylPatches
import Langlands.Endoscopy.LieKernel.RegularProof
import Langlands.Endoscopy.LieTrace.ColumnTransferProof
import Langlands.JacquetLanglands.LocalCharacter

/-! # Localizing Weyl integration to a single regular neighbourhood -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation LieKernel LieTrace MeasureTheory Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances _root_.Topology

universe u i o
namespace WeylPatches
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
  [LocallyOfFiniteType H.X.hom] {ψ : UnitaryAdditiveCharacter F} {Q : Kernel H ψ}

private def coeff (N : Q.Normalization) (z : Space H) : ℂ :=
  ↑(N.b z / N.a * lieDiscriminantFactor F z)

private theorem invariant (hq : Q.IsKernel) (N : Q.Normalization)
    {x : Space H} (hx : Regular H x) (g : rationalPoints H) :
    coeff N (g • x) = coeff N x := by
  have h := ((RegularProof.regular.2 H hq.reductive ψ Q hq.coherent).2 N).2.1 x _ hx
    (RegularLocal.regular_smul g hx) g (RegularLocal.sendsTorus_smul g rfl)
  unfold coeff lieDiscriminantFactor
  rw [← h, LeviDescentActual.lieDiscriminant_smul_rational]

private theorem local_coeff (hq : Q.IsKernel) (N : Q.Normalization)
    {z : Space H} (hz : Regular H z) : ∀ᶠ y in 𝓝 z, coeff N y = coeff N z := by
  have h := (RegularProof.regular.1 H hq.reductive).2.2 z hz
  have hb := ((RegularProof.regular.2 H hq.reductive ψ Q hq.coherent).2 N).2.2 z hz
  filter_upwards [h.2, hb] with y hy hby
  simp only [coeff, hby, hy.2.1]

private theorem restrict_coeff (hq : Q.IsKernel) (N : Q.Normalization)
    (f : SchwartzBruhat (Space H)) (c : ℂ) (hc : ∀ y, f y ≠ 0 → coeff N y = c) :
    (fun x => coeff N x * Q.J x f) = fun x => Q.J x f * c := by
  funext x
  by_cases hx : Regular H x
  · by_cases h : ∃ g : rationalPoints H, f (g • x) ≠ 0
    · obtain ⟨g, hg⟩ := h
      rw [← invariant hq N hx g, hc _ hg, mul_comm]
    · rw [OrbitalRows.J_zero Q x f (fun g => not_ne_iff.mp (fun hn => h ⟨g, hn⟩)),
        mul_zero, zero_mul]
  · simp [Kernel.J, hx]
end WeylPatches
open WeylPatches

set_option maxHeartbeats 1000000 in
theorem weylPatches : WeylPatchesStatement.{u,i,o} := by
  intro F _ _ _ _ _ H _ _ ψ Q E I B Ω _ m p hq hd z hz U hU
  have := t2Space_of_finiteDimensional F (Space H)
  have := locallyCompactSpace_of_finiteDimensional F (Space H)
  have := IsModuleTopology.isTopologicalAddGroup F (Space H)
  have := secondCountableTopology_of_finiteDimensional F (Space H)
  have := compactOpenExhaustion_of_finiteDimensional F (Space H)
  have : TotallyDisconnectedSpace F := LocalField.nonarchimedeanLocalFieldTotallyDisconnected F
  have : TotallyDisconnectedSpace (Space H) :=
    (finiteDimensionalCoordinates F (Space H)).toHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have : Q.dx.IsAddHaarMeasure := isAddHaarMeasure_selfDualMeasure
    (isSelfDualBicharacter_pairingCharacter ψ Q.pairing.symmetric Q.pairing.nonsingular)
  obtain ⟨N⟩ := hq.normalization
  obtain ⟨V, hsub, ho, hzV⟩ := mem_nhds_iff.mp (inter_mem hU (local_coeff hq N hz))
  obtain ⟨C, hc, hco, hzc, hcv⟩ := JacquetLanglands.exists_isCompact_isClopen_subset ho hzV
  let f := Hecke.TestFunction.characteristic hco hc
  have hs : Function.support (f : Space H → ℂ) = C :=
    Hecke.TestFunction.support_characteristic hco hc
  refine ⟨f, ?_, ?_⟩
  · change Function.support (f : Space H → ℂ) ⊆ U
    rw [hs]
    exact hcv.trans (hsub.trans Set.inter_subset_left)
  have hweyl : Q.WeylSum E (fun x => coeff N x * Q.J x f) (∫ x, f x ∂Q.dx) :=
    hq.integration N E f
  rw [restrict_coeff hq N f (coeff N z) (fun y hy => (hsub (hcv (hs ▸
    (show y ∈ Function.support (f : Space H → ℂ) from hy)))).2)] at hweyl
  have he := hd _ _ _ hweyl
  rw [integral_const_mul] at he
  intro h
  rw [h, mul_zero] at he
  change (∫ y, C.indicator (fun _ => (1 : ℂ)) y ∂Q.dx) = 0 at he
  rw [integral_indicator_const _ hco.isClosed.measurableSet, Measure.real] at he
  have hp := ENNReal.toReal_pos (hco.isOpen.measure_pos Q.dx ⟨z, hzc⟩).ne' hc.measure_lt_top.ne
  exact (show (↑(Q.dx C).toReal : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hp.ne') (by simpa using he)

end Langlands.Endoscopy.Generic
