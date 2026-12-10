import Langlands.Representation.Classification.RelativeOppositeImage
import Langlands.Representation.Classification.RegularLanglandsHeadComparisonReduction
import Langlands.Representation.Classification.RelativeRegularComparisonProof

/-!
# Images of maps between standard modules and their opposites

For Langlands data in tempered form on `GL_n` (irreducible tempered blocks with
strictly decreasing real exponents), let `μ` be the real Levi twist of the tensor
product of the blocks. The image of every nonzero intertwiner from the normalized
upper induction of `μ`, the standard module, to the normalized opposite induction
of `μ` is irreducible.
-/

noncomputable section

namespace Langlands.TemperedOppositeImage

open CategoryTheory GeneralLinear Geometric RelativeJacquetMultiplicity RelativeRegularComparison

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData) {n : ℕ}

/-- The tensor product `ν^(u_1) π_1 ⊗ ⋯ ⊗ ν^(u_r) π_r` of the twisted blocks of a
tempered Langlands datum, as a representation of the block Levi. -/
def twistedTensor (d : T.TemperedLanglandsDatum.{max uF uV, uF} n) :
    Rep.{max uF uV} ℂ (d.shape.Levi F.Carrier) :=
  letI := T.topology
  Rep.of (d.shape.blockTensor
    (fun i => (T.twistedBlocks d.shape d.blocks d.exponent i).representation))

/-- The twisted tensor is the real Levi twist of the untwisted tensor of the blocks. -/
theorem twistedTensor_eq (d : T.TemperedLanglandsDatum.{max uF uV, uF} n) :
    letI := T.topology
    twistedTensor T d = Rep.of (T.leviRealPowerTwist d.shape d.exponent
      (d.shape.blockTensor (fun i => (d.blocks i).representation))) := by
  let := T.topology
  rw [twistedTensor, RegularHeadExistence.blockTensor_twistedBlocks]
  rfl

/-- The image of every nonzero intertwiner from the standard module of a tempered
Langlands datum, in its Levi-twist form, to the opposite induction of the same Levi
representation is irreducible. -/
theorem isIrreducible_image (hn : 0 < n) (d : T.TemperedLanglandsDatum.{max uF uV, uF} n)
    (f : letI := T.topology
      RelativeOppositeImage.upper T d.shape (twistedTensor T d) ⟶
        RelativeOppositeImage.opposite T d.shape (twistedTensor T d))
    (hf : f ≠ 0) :
    letI := T.topology
    (SmoothRep.image f).IsIrreducible := by
  let := T.topology
  let π : Rep.{max uF uV} ℂ (d.shape.Levi F.Carrier) :=
    Rep.of (d.shape.blockTensor (fun i => (d.blocks i).representation))
  have hadm : ∀ i, IsAdmissible (d.blocks i).representation :=
    fun i => (d.tempered i).isAdmissible
  let (i : Fin d.shape.length) :
      Representation.IsIrreducible (d.blocks i).representation := d.irreducible i
  have hπi : Representation.IsIrreducible π.ρ :=
    FiniteTensor.isIrreducible_external (fun i => (d.blocks i).representation)
      (fun i φ =>
        (admissibleSchur_scalarEndomorphism _ (hadm i) (d.irreducible i) φ).exists)
  have hπt : IsLeviTempered T d.shape π :=
    (glBlockTensorTempered.{uF, max uF uV} p F T n hn d.shape
      (fun i => d.blocks i) (fun i => (d.blocks i).representation)
      d.irreducible hadm).mp d.tempered
  obtain ⟨Q, R, S, h, ω, v₀, σ, hωi, hωc, hωu, hv₀, hσi, hσsq,
      qFM, qMC, qFC, hqFM, hqMC, hqFC⟩ :=
    glTemperedJointSupport.{uF, max uF uV} p F T n hn d.shape π hπi hπt
  obtain ⟨m, hm, hin, hout, -⟩ :=
    glRelativeRegularComparison.{uF, max uF uV, max uF uV, max uF uV}
      p F T n hn d.shape Q R S h ω hωi hωc hωu v₀ hv₀ σ hσi hσsq
      ⟨qFM, hqFM⟩ π hπi hπt ⟨qMC, hqMC⟩ ⟨qFC, hqFC⟩
      d.exponent d.strictAnti
  have hμi : Representation.IsIrreducible (twistedTensor T d).ρ := by
    rw [twistedTensor_eq]
    exact (T.isIrreducible_leviRealPowerTwist_iff d.shape d.exponent π.ρ).mpr hπi
  have hμa : IsAdmissible (twistedTensor T d).ρ := by
    rw [twistedTensor_eq]
    exact (T.isAdmissible_leviRealPowerTwist_iff d.shape d.exponent π.ρ).mpr hπt.isAdmissible
  let τ := fineTwist T d.shape S (h ▸ ω) (h ▸ v₀) d.exponent
  have hin' : HasJordanHolderMultiplicity (innerJacquet T d.shape S (twistedTensor T d)) τ m := by
    rw [twistedTensor_eq]
    exact hin
  have hout' : HasJordanHolderMultiplicity (ambientJacquet T d.shape S (twistedTensor T d)) τ m := by
    rw [twistedTensor_eq]
    exact hout
  exact RelativeOppositeImage.isIrreducible_image T hn d.shape S τ (twistedTensor T d)
    hμi hμa m hm hin' hout' f hf

end Langlands.TemperedOppositeImage
