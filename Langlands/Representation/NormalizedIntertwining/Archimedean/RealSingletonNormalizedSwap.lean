import Langlands.Group.GL.InversionRoots
import Langlands.Representation.Archimedean.RealRankOneStandardModule
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentSimplePresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealRankOneParity
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizePresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedParameters

/-! # Closed-half-plane holomorphy for real singleton swaps -/

noncomputable section

open MeasureTheory Set
open scoped TensorProduct Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
  BlockShape RealBlockRotation RealRankOneMoments

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}
  {N : ℕ} {B : BlockShape N} {π : Blocks F B} {σ : Equiv.Perm (Fin B.length)}

/-- If the entire denominator of an unnormalized presentation divides the scalar
normalizing denominator, its quotient gives a normalized presentation with the
normalizing numerator as denominator. -/
theorem normalizedHolomorphicAt_of_den_factor {a : Fˣ} {s : Fin B.length → ℂ}
    {ds : Fin B.length → List S.Param}
    {U : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hds : IsBlockParameters S π ds) (hU : IsUnnormalizedPresentation (S.selfDualMeasure a) σ π U)
    {c : (Fin B.length → ℂ) → ℂ} (hc : Differentiable ℂ c)
    (hfactor : ∀ t, normalizingDenominator S σ ds a t = U.den t * c t)
    (hs : normalizingNumerator S σ ds s ≠ 0) : IsNormalizedHolomorphicAt S a σ π s := by
  let P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ) := {
    den := normalizingNumerator S σ ds
    den_differentiable := normalizingNumerator_differentiable σ ds
    den_ne_zero := ⟨s, hs⟩
    chartNumerator := fun t => c t • U.chartNumerator t
    chartNumerator_differentiable := fun φ k m => by
      change Differentiable ℂ (fun t => c t * U.chartNumerator t φ k m)
      exact hc.mul (U.chartNumerator_differentiable φ k m)
    num := fun t => c t • U.num t
    chart := fun t f => by
      change compactRestriction (c t • (U.num t).1 f) =
        c t • U.chartNumerator t (compactRestriction f)
      rw [map_smul, U.chart] }
  refine ⟨P, ⟨ds, U, hds, hU, fun t => ?_⟩, hs⟩
  change (normalizingNumerator S σ ds t * U.den t) • (c t • U.num t) =
    (normalizingNumerator S σ ds t * normalizingDenominator S σ ds a t) • U.num t
  rw [hfactor t, smul_smul, mul_assoc]

/-- A real determinant character contained in a block space gives a singleton Langlands
parameter of that block. -/
theorem isRealLanglandsParameter_singleton_of_mem (b : Block ℝ 1) (d : RealCharacterData)
    (hmem : RealRankOneStandardModule.characterVector d ∈ b.space) :
    IsRealLanglandsParameter b [.character d] := by
  let V := RealRankOneStandardModule.KF d
  have hV : V ≤ b.KFinite := by
    intro f hf
    refine ⟨?_, hf.2⟩
    have he : f = f 1 • RealRankOneStandardModule.characterVector d := by
      funext g
      rw [RealRankOneStandardModule.eval_formula d hf.1.1 g]
      exact mul_comm _ _
    rw [he]
    exact b.space.smul_mem _ hmem
  let T := Submodule.inclusion hV
  refine ⟨by simp [realRank, RealBlock.rank], by simp [IsRealLanglandsOrdered],
    by simp, T, ?_, ?_⟩
  · intro hz
    have he := congrArg (fun v : b.KFinite => v.val 1) (LinearMap.congr_fun hz
      (⟨_, RealRankOneStandardModule.characterVector_mem d⟩ : V))
    simp [T] at he
  · constructor
    · intro k f
      let ku : Matrix.unitaryGroup (Fin 1) ℝ := ⟨k.val.val, k.2⟩
      have hk : Unitary.toUnits ku = k.val := Units.ext rfl
      have hf : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear 1 ℝ) k.val f.val ∈ V := by
        rw [← hk, ← realStandardRep_apply_coe]
        exact (realStandardRep 1 [.character d] ku f).property
      refine ⟨hf, Subtype.ext ?_⟩
      change Whittaker.rightTranslation ℂ (Langlands.GeneralLinear 1 ℝ) k.val f.val =
        (b.gkRep ku (T f)).val
      rw [Block.gkRep, kFiniteRep_apply_coe, hk]
      rfl
    · intro X f
      have hf : rightDerivative (matrixModel ℝ 1) X f.val ∈ V := by
        rw [← realStandardLie_one_tmul_apply_coe]
        exact (realStandardLie 1 [.character d] (1 ⊗ₜ X) f).property
      refine ⟨hf, Subtype.ext ?_⟩
      change rightDerivative (matrixModel ℝ 1) X f.val = (b.gkLie (1 ⊗ₜ X) (T f)).val
      rw [Block.gkLie, kFiniteLie_one_tmul_apply_coe]
      rfl

variable {n : ℕ} {i j : Fin n}

private theorem blockRotation_pi_eq_adjacentDiagonal (hij : j.val = i.val + 1) :
    blockRotation n i Real.pi = Iwasawa.diagonalUnits (adjacentDiagonal ℝ i j (-1) (-1)) := by
  have hp : (i : ℕ) + 1 < n := hij ▸ j.isLt
  have hi : RealBlockRotation.ia hp = i := Fin.ext rfl
  have hj : RealBlockRotation.ib hp = j := Fin.ext hij.symm
  have hne : i ≠ j := by omega
  rw [blockRotation_pi hp, hi, hj]
  apply Units.ext
  rw [Units.val_mul, Unitary.val_toUnits_apply, Unitary.val_toUnits_apply,
    signReflection_val, signReflection_val, Matrix.diagonal_mul_diagonal,
    Iwasawa.diagonalUnits_val]
  congr 1
  funext k
  by_cases hki : k = i <;> by_cases hkj : k = j <;>
    simp [adjacentDiagonal, hki, hkj, hne, hne.symm]

private theorem real_singleton_angleIntegral (hij : j.val = i.val + 1)
    {π : Blocks ℝ (singletons n)} (d : Fin n → RealCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (realSingletonChar d a g : ℂ) * v.val 1)
    (f : inducedKFinite π 0) (k : Matrix.unitaryGroup (Fin n) ℝ) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ u, 0 < u.re →
      let W := fun θ : ℝ => (Real.sin θ : ℂ) ^ (u - 1) *
        f.val (blockRotation n i θ * Unitary.toUnits k)
      IntegrableOn W (Ioo 0 Real.pi) ∧
        H u = parityRegularizer ((d i).parity + (d j).parity).val u * ∫ θ in Ioo 0 Real.pi, W θ := by
  have hp : (i : ℕ) + 1 < n := hij ▸ j.isLt
  obtain ⟨D, hD⟩ := RealBlockFourierFinite.exists_trigPoly_of_mem_kFiniteVectors hp
    f.2.1.1.continuous f.2.2
  apply RealRankOneFourier.exists_differentiable_trigPolyIntegral_of_parity
    (hD (Unitary.toUnits k) k.2) ((d i).parity + (d j).parity).isLt
  intro θ
  rw [add_comm θ Real.pi, blockRotation_add, blockRotation_pi_eq_adjacentDiagonal hij, mul_assoc,
    inducedKFinite_apply_diagonalUnits (realSingletonChar d) hχ,
    real_adjacentDiagonal_neg_character d 0 (by omega)]

/-- The normalized real adjacent swap for tempered singleton blocks is regular on the
closed half-plane of their inversion difference. -/
def RealSingletonAdjacentHolomorphy : Prop :=
  ∀ (a : ℝˣ) (n : ℕ) (π : Blocks ℝ (singletons n)),
    (∀ k, (π k).IsIrreducibleAdmissible ∧ IsTemperedBlock realParameterSystem (π k)) →
    ∀ (i j : Fin n), j.val = i.val + 1 →
      ∀ s : Fin n → ℂ, 0 ≤ (s i - s j).re →
        IsNormalizedHolomorphicAt realParameterSystem a (adjacentPerm i j) π s

/-- The parity regularizer for the singleton integral is the Gamma part of the reciprocal
real local factor. Its remaining power of `π` and the epsilon factor are entire. -/
theorem realSingletonAdjacentHolomorphy : RealSingletonAdjacentHolomorphy := by
  intro a n π hπ i j hij s hs
  choose d hmem hχ using fun k => exists_realCharacterData_of_block (π k) (hπ k).1
  let σ := adjacentPerm i j
  let ds (k : Fin n) : List realParameterSystem.Param := [.character (d k)]
  let ε := ((d i).parity + (d j).parity).val
  let u (t : Fin n → ℂ) := t i - t j + (d i).exponent - (d j).exponent
  have hds : IsBlockParameters realParameterSystem π ds := fun k =>
    isRealLanglandsParameter_singleton_of_mem (π k) (d k) (hmem k)
  have htemp := realBlockParameters_tempered (fun k => (hπ k).1) (fun k => (hπ k).2) hds
  have hinv : permutationInversions n σ = {(i, j)} := permutationInversions_adjacentSwap hij.symm
  have hcone : ∀ ij ∈ permutationInversions n σ, 0 ≤ (s ij.1 - s ij.2).re := by
    rw [hinv]
    intro ij hij'
    obtain rfl := Finset.mem_singleton.mp hij'
    exact hs
  obtain ⟨U, hU, hUden⟩ := exists_real_adjacentPresentation_of_angleIntegral hij d hχ hmem
    (realParameterSystem.selfDualMeasure a) (parityRegularizer ε)
    (differentiable_parityRegularizer ε)
    (fun z hz => parityRegularizer_ne_zero (by positivity))
    (real_singleton_angleIntegral hij d hχ)
  let e (t : Fin n → ℂ) : ℂ :=
    realParameterSystem.pairEpsilon (ds i) ((ds j).map realParameterSystem.dual) a (t i - t j)
  let c (t : Fin n → ℂ) := (Real.pi : ℂ) ^ ((u t + (ε : ℂ)) / 2) * e t
  have hu : Differentiable ℂ u :=
    (((differentiable_apply i).sub (differentiable_apply j)).add_const _).sub_const _
  have he : Differentiable ℂ e := (realPairEpsilon_differentiable a _ _).comp
    ((differentiable_apply i).sub (differentiable_apply j))
  have hpow : Differentiable ℂ (fun z : ℂ => (Real.pi : ℂ) ^ z) :=
    differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hshift : Differentiable ℂ (fun t => (u t + (ε : ℂ)) / 2) := by
    simpa only [div_eq_mul_inv] using (hu.add_const (ε : ℂ)).mul_const ((2 : ℂ)⁻¹)
  have hpow' : Differentiable ℂ (fun t => (Real.pi : ℂ) ^ ((u t + (ε : ℂ)) / 2)) :=
    hpow.comp hshift
  have hc : Differentiable ℂ c := hpow'.mul he
  refine normalizedHolomorphicAt_of_den_factor hds hU hc (fun t => ?_)
    ((realNormalizingFactors_ne_zero_of_tempered σ ds s htemp.2).1 hcone)
  rw [hUden, normalizingDenominator, hinv, Finset.prod_singleton]
  change (realPairLFactor [.character (d i)] [.character (d j).inverse]).denominator
    (t i - t j) * e t = parityRegularizer ε (u t) * c t
  rw [realPairLFactor, show realPairBlocks [.character (d i)] [.character (d j).inverse] =
    [.character ((d i).mul (d j).inverse)] from rfl, realLFactor_singleton]
  change (Complex.Gammaℝ (t i - t j +
    (((d i).mul (d j).inverse).exponent + (ε : ℂ))))⁻¹ * e t = _
  have harg : t i - t j + (((d i).mul (d j).inverse).exponent + (ε : ℂ)) =
      u t + (ε : ℂ) := by
    change t i - t j + (((d i).exponent + -(d j).exponent) + _) = _
    dsimp [u]
    ring
  rw [harg, Complex.Gammaℝ, mul_inv, ← Complex.cpow_neg,
    show -(-(u t + (ε : ℂ)) / 2) = (u t + (ε : ℂ)) / 2 by ring]
  unfold parityRegularizer c
  ring

end Langlands.NormalizedIntertwining.Archimedean
