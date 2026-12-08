import Langlands.Group.GL.InversionRoots
import Langlands.Representation.Archimedean.RealRankOneStandardModule
import Langlands.Representation.Archimedean.RealBlockMultiplierGeneric
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentSimplePresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactWeights
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesCompactPicture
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

open Filter RealRankOneFourier RealBlockFourierFinite RealBlockMultiplier
open scoped _root_.Topology

private theorem real_singleton_pair_denominator (d : Fin n → RealCharacterData) (x : ℂ) :
    (realParameterSystem.pairL [.character (d i)]
      ([.character (d j)].map realParameterSystem.dual)).denominator x =
      (Complex.Gammaℝ (x + (d i).exponent - (d j).exponent +
        (((d i).parity + (d j).parity).val : ℂ)))⁻¹ := by
  change (realPairLFactor [.character (d i)] [.character (d j).inverse]).denominator x = _
  rw [realPairLFactor, show realPairBlocks [.character (d i)] [.character (d j).inverse] =
    [.character ((d i).mul (d j).inverse)] from rfl, realLFactor_singleton]
  change (Complex.Gammaℝ (x + (((d i).mul (d j).inverse).exponent +
    (((d i).parity + (d j).parity).val : ℂ))))⁻¹ = _
  congr 2
  change x + (((d i).exponent + -(d j).exponent) + _) = _
  ring

private theorem real_compactRestriction_at_one {m : ℕ} {C : BlockShape m}
    {π : Blocks ℝ C} {t : Fin C.length → ℂ} (f : inducedKFinite π t)
    (k : unitaryCompact ℝ m) : compactRestriction f k 1 = f.val k.val := by
  change slice C t f.val k.val 1 = _
  rw [slice, PrincipalSeries.inducingCharacter_one, inv_one, one_mul, map_one, one_mul]

private theorem real_compact_chart_at_one {π : Blocks ℝ (singletons n)}
    {τ : Equiv.Perm (Fin (singletons n).length)}
    (P : MeromorphicFamily π (permutedBlocks τ π) id (permutedParameter τ))
    (t : Fin n → ℂ) (f : inducedKFinite π t) (k : unitaryCompact ℝ n) :
    P.chartNumerator t (compactRestriction f) k 1 = ((P.num t).val f).val k.val := by
  have h := congrFun (congrFun (P.chart t f) k) 1
  change compactRestriction ((P.num t).val f) k 1 =
    P.chartNumerator t (compactRestriction f) k 1 at h
  rw [real_compactRestriction_at_one] at h
  exact h.symm

private theorem real_singleton_angle_formula {π : Blocks ℝ (singletons n)}
    (hij : j.val = i.val + 1) (d : Fin n → RealCharacterData)
    (hχ : ∀ l (v : (π l).KFinite) g, v.val g = (realSingletonChar d l g : ℂ) * v.val 1)
    (μ : Langlands.HarmonicAnalysis.AdditiveHaarMeasure ℝ)
    (s t : Fin n → ℂ) (f : inducedKFinite π s) (k : unitaryCompact ℝ n)
    {D : ℕ} (hF : (fun θ : ℝ => f.val (blockRotation n i θ * k.val)) ∈ trigPoly D)
    (hu : 0 < (t i - t j + (d i).exponent - (d j).exponent).re) (φ : ℝ)
    {A} (hA : IsIntertwiningIntegral μ (adjacentPerm i j) π t A) :
    let ε := ((d i).parity + (d j).parity).val
    let u := t i - t j + (d i).exponent - (d j).exponent
    (A.val (changeExponents (singletons n) π s t f)).val (blockRotation n i φ * k.val) =
      (Measure.addHaarScalarFactor μ.measure (volume : Measure ℝ) : ℂ) *
        (Complex.I ^ ε * (Complex.Gammaℝ (u + (ε : ℂ)) / Complex.Gammaℝ (u + (ε : ℂ) + 1))) *
          rotationFourierMultiplier ε D (fun θ => f.val (blockRotation n i θ * k.val)) u φ := by
  let F (θ : ℝ) := f.val (blockRotation n i θ * k.val)
  let u := t i - t j + (d i).exponent - (d j).exponent
  let ε := ((d i).parity + (d j).parity).val
  let f' := changeExponents (singletons n) π s t f
  let g := blockRotation n i φ * k.val
  have hg : g ∈ unitaryCompact ℝ n := mul_mem (blockRotation_mem_unitaryCompact n i φ) k.2
  have hsign (θ : ℝ) : F (θ + Real.pi) = (-1 : ℂ) ^ ε * F θ := by
    unfold F
    rw [add_comm θ Real.pi, blockRotation_add, blockRotation_pi_eq_adjacentDiagonal hij, mul_assoc,
      inducedKFinite_apply_diagonalUnits (realSingletonChar d) hχ,
      real_adjacentDiagonal_neg_character d s (by omega)]
  have hF' (θ : ℝ) : f'.val (blockRotation n i θ * g) = F (θ + φ) := by
    let q : unitaryCompact ℝ n :=
      ⟨blockRotation n i θ * g, mul_mem (blockRotation_mem_unitaryCompact n i θ) hg⟩
    have h := congrFun (congrFun (compactRestriction_changeExponents (singletons n) π s t f) q) 1
    have hq : f'.val q.val = f.val q.val := by
      simpa only [real_compactRestriction_at_one] using h
    change f'.val q.val = _
    rw [hq]
    simp only [q, F, blockRotation_add, mul_assoc, g]
  have hchart (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :
      f'.val (adjacentSignedChart ℝ i j (by omega) (RealSwapLandingRankOne.cotan θ) * g) =
        (Real.sin θ : ℂ) ^ (u + 1) * f'.val (blockRotation n i θ * g) :=
    eval_adjacentSignedChart_real d hχ hij f' g (RealSwapLandingRankOne.sin_pos_of_mem_Ioo hθ)
  obtain ⟨hint, hangle⟩ := angleIntegral_translate_eq_fourierMultiplier hF
    ((d i).parity + (d j).parity).isLt hsign hu φ
  have hW : IntegrableOn (fun θ : ℝ => (Real.sin θ : ℂ) ^ (u - 1) *
        f'.val (blockRotation n i θ * g)) (Ioo 0 Real.pi) := by
    simpa only [hF'] using hint
  obtain ⟨_, hI⟩ := real_adjacentSwapIntegral_eq_angleIntegral hij μ f'.val g u hchart hW
  have ha := (hA f' g).2
  change (∫ x, adjacentSwapIntegrand ℝ i j f'.val g x ∂(Measure.pi fun _ => μ.measure)) =
    (A.val f').val g at ha
  dsimp only
  change (A.val f').val g = _
  rw [← ha, hI]
  simp_rw [hF']
  rw [hangle]
  ring

/-- Real singleton adjacent normalized exchanges have an injective regular value
when the two spectral parameters have equal real parts. -/
def RealSingletonAdjacentBoundaryInjectivity : Prop :=
  ∀ (a : ℝˣ) (n : ℕ) (π : Blocks ℝ (singletons n)),
    (∀ k, (π k).IsIrreducibleAdmissible ∧ IsTemperedBlock realParameterSystem (π k)) →
    ∀ (i j : Fin n), j.val = i.val + 1 →
      ∀ s : Fin n → ℂ, (s i - s j).re = 0 →
        ∃ A : InducedMap (B := singletons n) (B' := permutedShape (singletons n) (adjacentPerm i j))
            π s (permutedBlocks (adjacentPerm i j) π) (permutedParameter (adjacentPerm i j) s),
          IsNormalizedValue realParameterSystem a (adjacentPerm i j) π s A ∧ Function.Injective A.val

set_option maxHeartbeats 2400000 in
/-- The Gamma normalization cancels the common quotient of the rotation modes.
The remaining mode factors stay nonzero at the boundary. -/
theorem realSingletonAdjacentBoundaryInjectivity : RealSingletonAdjacentBoundaryInjectivity := by
  intro a n π hπ i j hij s hs
  let σ := adjacentPerm i j
  obtain ⟨P, ⟨es, U, hes, hU, hPU⟩, hPs⟩ :=
    realSingletonAdjacentHolomorphy a n π hπ i j hij s hs.ge
  refine ⟨P.value s, ⟨P, ⟨es, U, hes, hU, hPU⟩, hPs, rfl⟩, ?_⟩
  choose d hmem hχ using fun k => exists_realCharacterData_of_block (π k) (hπ k).1
  let ds (l : Fin n) : List realParameterSystem.Param := [.character (d l)]
  have hds : IsBlockParameters realParameterSystem π ds := fun l =>
    isRealLanglandsParameter_singleton_of_mem (π l) (d l) (hmem l)
  have htemp := (realBlockParameters_tempered (fun l => (hπ l).1) (fun l => (hπ l).2) hds).2
  have heq : es = ds := by
    funext l
    exact List.perm_singleton.mp
      (realLanglandsParameter_perm_of_tempered (hπ l).1 (hds l) (hes l) (htemp l)).symm
  subst es
  let ε := ((d i).parity + (d j).parity).val
  let u (t : Fin n → ℂ) := t i - t j + (d i).exponent - (d j).exponent
  let e (t : Fin n → ℂ) : ℂ :=
    realParameterSystem.pairEpsilon (ds i) ((ds j).map realParameterSystem.dual) a (t i - t j)
  let μ := realParameterSystem.selfDualMeasure a
  let cμ := (Measure.addHaarScalarFactor μ.measure (volume : Measure ℝ) : ℂ)
  have hdi (l : Fin n) : (d l).exponent.re = 0 := htemp l (.character (d l)) (by simp [ds])
  have hus : (u s).re = 0 := by
    simp only [u, Complex.add_re, Complex.sub_re, hdi, add_zero, sub_zero]
    simpa only [Complex.sub_re] using hs
  have hinv : permutationInversions n σ = {(i, j)} := permutationInversions_adjacentSwap hij.symm
  have hnum (t : Fin n → ℂ) : normalizingNumerator realParameterSystem σ ds t =
      (Complex.Gammaℝ (u t + (ε : ℂ) + 1))⁻¹ := by
    rw [normalizingNumerator, hinv, Finset.prod_singleton]
    rw [real_singleton_pair_denominator]
    congr 2
    unfold u
    ring
  have hden (t : Fin n → ℂ) : normalizingDenominator realParameterSystem σ ds a t =
      (Complex.Gammaℝ (u t + (ε : ℂ)))⁻¹ * e t := by
    rw [normalizingDenominator, hinv, Finset.prod_singleton]
    rw [real_singleton_pair_denominator]
  have hed : Differentiable ℂ e := (realPairEpsilon_differentiable a _ _).comp
    ((differentiable_apply i).sub (differentiable_apply j))
  obtain ⟨b, hb⟩ := id hU
  have hright (t : Fin n → ℂ) (ht : b < (t i - t j).re) :
      U.IsRegularAt t ∧ IsIntertwiningIntegral μ σ π t (U.value t) := by
    apply hb t
    change ∀ ij ∈ permutationInversions n σ, b < (t ij.1 - t ij.2).re
    rw [hinv]
    intro ij h
    obtain rfl := Finset.mem_singleton.mp h
    exact ht
  have hne (m : ℕ) :
      u s ≠ ((ε : ℕ) : ℂ) + 2 * m + 1 ∧ u s ≠ -(((ε : ℕ) : ℂ) + 2 * m + 1) := by
    constructor <;> intro h <;> have hre := congrArg Complex.re h <;>
      norm_num [Complex.add_re, Complex.mul_re, hus] at hre <;>
      linarith [Nat.cast_nonneg (α := ℝ) ε, Nat.cast_nonneg (α := ℝ) m]
  have hm (l : ℤ) : genericMultiplier (u s) (ε : ℤ) l ≠ 0 :=
    genericMultiplier_ne_zero_of_ne (fun m => by simpa using (hne m).1)
      (fun m => by simpa using (hne m).2) l
  apply (injective_iff_map_eq_zero (P.value s).val).mpr
  intro f hf
  apply kRestriction_injective (realSingletonChar d) hχ s
  funext k
  change f.val k.val = 0
  let F (θ : ℝ) := f.val (blockRotation n i θ * k.val)
  obtain ⟨D, hD⟩ := exists_trigPoly_of_mem_kFiniteVectors (show i.val + 1 < n from hij ▸ j.isLt)
    f.2.1.1.continuous f.2.2
  have hF : F ∈ trigPoly D := hD k.val k.2
  let path (z : ℂ) (l : Fin n) := s l + if l = i then z else 0
  have hpath₀ : path 0 = s := by funext l; simp [path]
  have hpathd : Differentiable ℂ path := by
    apply differentiable_pi.mpr
    intro l
    by_cases h : l = i <;> simp only [path, h, ↓reduceIte] <;> fun_prop
  have hdiff (z : ℂ) : path z i - path z j = s i - s j + z := by
    have hji : j ≠ i := by omega
    simp only [path, ↓reduceIte, hji, add_zero]
    ring
  have hupath (z : ℂ) : u (path z) = u s + z := by
    unfold u
    rw [hdiff]
    ring
  have hpath_re (z : ℂ) : (path z i - path z j).re = z.re := by
    rw [hdiff, Complex.add_re, hs, zero_add]
  have hC : IsPreconnected {z : ℂ | -1 < z.re} :=
    (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear (-1 : ℝ)).isPreconnected
  have hformula (φ : ℝ) : rotationFourierMultiplier ε D F (u s) φ = 0 := by
    let kφ : unitaryCompact ℝ n :=
      ⟨blockRotation n i φ * k.val, mul_mem (blockRotation_mem_unitaryCompact n i φ) k.2⟩
    let L (z : ℂ) := P.chartNumerator (path z) (compactRestriction f) kφ 1
    let R (z : ℂ) := P.den (path z) * (cμ * Complex.I ^ ε * e (path z)) *
      rotationFourierMultiplier ε D F (u s + z) φ
    have hL : AnalyticOnNhd ℂ L {z : ℂ | -1 < z.re} := fun z _ =>
      ((P.chartNumerator_differentiable (compactRestriction f) kφ 1).comp hpathd).analyticAt z
    have hR : AnalyticOnNhd ℂ R {z : ℂ | -1 < z.re} := by
      intro z hz
      refine (((P.den_differentiable.comp hpathd).analyticAt z).mul
        (((hed.const_mul (cμ * Complex.I ^ ε)).comp hpathd).analyticAt z)).mul ?_
      apply (analyticAt_rotationFourierMultiplier ε D F φ (u := u s + z) ?_).comp
        (analyticAt_const.add analyticAt_id)
      change -1 < z.re at hz
      simpa only [Complex.add_re, hus, zero_add] using hz
    have hfar (z : ℂ) (hz : max b 0 < z.re) : L z = R z := by
      let t := path z
      let f' := changeExponents (singletons n) π s t f
      have hbt : b < (t i - t j).re := by
        change b < (path z i - path z j).re
        rw [hpath_re]
        exact (le_max_left _ _).trans_lt hz
      have htu : 0 < (u t).re := by
        change 0 < (u (path z)).re
        rw [hupath, Complex.add_re, hus, zero_add]
        exact (le_max_right _ _).trans_lt hz
      obtain ⟨htU, htI⟩ := hright t hbt
      have hval : ((U.value t).val f').val kφ.val =
          cμ * (Complex.I ^ ε *
            (Complex.Gammaℝ (u t + (ε : ℂ)) / Complex.Gammaℝ (u t + (ε : ℂ) + 1))) *
            rotationFourierMultiplier ε D F (u t) φ :=
        real_singleton_angle_formula hij d hχ μ s t f k hF htu φ htI
      have hchart : L z = ((P.num t).val f').val kφ.val := by
        calc
          _ = P.chartNumerator t (compactRestriction f') kφ 1 :=
            congrArg (fun q : CompactChart ℝ (singletons n) => P.chartNumerator t q kφ 1)
              (compactRestriction_changeExponents (singletons n) π s t f).symm
          _ = _ := real_compact_chart_at_one (τ := σ) P t f' kφ
      have hT := congrArg (fun A : InducedMap (B := singletons n)
          (B' := permutedShape (singletons n) σ) π t
          (permutedBlocks σ π) (permutedParameter σ t) => (A.val f').val kφ.val) (hPU t)
      change (normalizingNumerator realParameterSystem σ ds t * U.den t) *
          ((P.num t).val f').val kφ.val =
        (P.den t * normalizingDenominator realParameterSystem σ ds a t) *
          ((U.num t).val f').val kφ.val at hT
      have hUval : ((U.num t).val f').val kφ.val =
          U.den t * ((U.value t).val f').val kφ.val := by
        change _ = U.den t * ((U.den t)⁻¹ * ((U.num t).val f').val kφ.val)
        rw [← mul_assoc, mul_inv_cancel₀ htU, one_mul]
      have hΓ : Complex.Gammaℝ (u t + (ε : ℂ)) ≠ 0 := by
        apply Complex.Gammaℝ_ne_zero_of_re_pos
        simp only [Complex.add_re, Complex.natCast_re]
        positivity
      have hΓ' : Complex.Gammaℝ (u t + (ε : ℂ) + 1) ≠ 0 := by
        apply Complex.Gammaℝ_ne_zero_of_re_pos
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
        positivity
      rw [hnum t, hden t, hUval] at hT
      rw [hval] at hT
      rw [hchart]
      change ((P.num t).val f').val kφ.val =
        P.den t * (cμ * Complex.I ^ ε * e t) * rotationFourierMultiplier ε D F (u s + z) φ
      rw [← hupath]
      change _ = P.den t * (cμ * Complex.I ^ ε * e t) * rotationFourierMultiplier ε D F (u t) φ
      apply mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hΓ') htU)
      rw [hT, div_eq_mul_inv]
      linear_combination
        (P.den t * e t * U.den t * cμ * Complex.I ^ ε *
          (Complex.Gammaℝ (u t + (ε : ℂ) + 1))⁻¹ * rotationFourierMultiplier ε D F (u t) φ) *
          inv_mul_cancel₀ hΓ
    let z₀ : ℂ := ((max b 0 + 1 : ℝ) : ℂ)
    have h₀ : max b 0 < z₀.re := by dsimp [z₀]; norm_num
    have hz₀ : z₀ ∈ {z : ℂ | -1 < z.re} := by
      change -1 < z₀.re
      exact (by norm_num : (-1 : ℝ) < 0).trans ((le_max_right b 0).trans_lt h₀)
    have hagree : L =ᶠ[𝓝 z₀] R := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h₀] with z hz
      exact hfar z hz
    have he := hL.eqOn_of_preconnected_of_eventuallyEq hR hC hz₀ hagree
      (show (0 : ℂ) ∈ {z : ℂ | -1 < z.re} by norm_num)
    have hL₀ : L 0 = 0 := by
      unfold L
      rw [hpath₀]
      have hv := congrArg (fun w : inducedKFinite (permutedBlocks σ π) (permutedParameter σ s) =>
        w.val kφ.val) hf
      change (P.den s)⁻¹ * ((P.num s).val f).val kφ.val = 0 at hv
      exact (real_compact_chart_at_one (τ := σ) P s f kφ).trans
        ((mul_eq_zero.mp hv).resolve_left (inv_ne_zero hPs))
    have hμ : cμ ≠ 0 := by
      unfold cμ
      exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ.measure
        (volume : Measure ℝ)).ne'
    have he₀ : e s ≠ 0 := Units.ne_zero _
    rw [hL₀] at he
    simp only [R, hpath₀, add_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left
      (mul_ne_zero hPs (mul_ne_zero (mul_ne_zero hμ (pow_ne_zero _ Complex.I_ne_zero)) he₀))
  have hzero := eq_zero_of_rotationFourierMultiplier_eq_zero hF hm (funext hformula)
  have hz := congrFun hzero 0
  simpa only [F, blockRotation_zero, one_mul, Pi.zero_apply] using hz

end Langlands.NormalizedIntertwining.Archimedean
