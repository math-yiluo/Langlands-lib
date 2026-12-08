import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexRankOneWeight
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonNormalizedSwap

/-! # Closed-half-plane holomorphy for complex singleton swaps -/

noncomputable section

open MeasureTheory Set
open scoped TensorProduct Matrix.Norms.Operator Manifold NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean BlockShape
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open ComplexUnitary (chartCompact swapRadial)
open ComplexRankOneChart (diagonalCircle)
open ComplexRankOneMoments (chartRegularizer)
open RealBlockFourierFinite (expMode expMode_add)

set_option backward.isDefEq.respectTransparency false

/-- A complex determinant character contained in a block space gives a singleton Langlands
parameter of that block. -/
theorem isComplexLanglandsParameter_singleton_of_mem (b : Block ℂ 1)
    (d : ComplexCharacterData)
    (hmem : (fun g => (d.character (Matrix.GeneralLinearGroup.det g) : ℂ)) ∈ b.space) :
    IsComplexLanglandsParameter b [d] := by
  let V := kFiniteFunctions (complexStandardModule 1 [d]) (unitaryCompact ℂ 1)
  let ψ (g : Langlands.GeneralLinear 1 ℂ) := (d.character (Matrix.GeneralLinearGroup.det g) : ℂ)
  have hmul (g h : Langlands.GeneralLinear 1 ℂ) : ψ (g * h) = ψ g * ψ h := by
    simp [ψ, map_mul]
  have hψ : ψ ∈ V := by
    refine ⟨⟨b.smooth ψ hmem, ?_⟩, (mem_kFiniteVectors_iff _ _ _).mpr ?_⟩
    · intro a u g
      have hu : u.val = 1 := by
        apply Units.ext
        ext k l
        fin_cases k
        fin_cases l
        exact u.2.2 0
      rw [hu, mul_one, hmul]
      have ha : ψ (Iwasawa.diagonalUnits a) = principalSeriesCharacter ℂ 1 (complexPositionCharacter [d]) a := by
        have hd : Matrix.GeneralLinearGroup.det (Iwasawa.diagonalUnits a) = a 0 := by
          apply Units.ext
          simp [Iwasawa.diagonalUnits_val]
        simp [ψ, hd, principalSeriesCharacter, complexPositionCharacter]
      rw [ha]
    · apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {ψ})
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have hk : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear 1 ℂ) k.val ψ = ψ k.val • ψ := by
        funext g
        change ψ (g * k.val) = ψ k.val * ψ g
        rw [hmul, mul_comm]
      change Whittaker.rightTranslation ℂ (Langlands.GeneralLinear 1 ℂ) k.val ψ ∈ _
      rw [hk]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hV : V ≤ b.KFinite := by
    intro f hf
    refine ⟨?_, hf.2⟩
    have he : f = f 1 • ψ := by
      funext g
      have h := hf.1.2 (fun _ : Fin 1 => Matrix.GeneralLinearGroup.det g) 1 1
      have hd : Iwasawa.diagonalUnits (fun _ : Fin 1 => Matrix.GeneralLinearGroup.det g) = g := by
        apply Units.ext
        ext k l
        fin_cases k
        fin_cases l
        simp [Iwasawa.diagonalUnits_val]
      simpa [hd, principalSeriesCharacter, complexPositionCharacter, ψ, mul_comm] using h
    rw [he]
    exact b.space.smul_mem _ hmem
  let T := Submodule.inclusion hV
  refine ⟨rfl, by simp [IsComplexLanglandsOrdered], T, ?_, ?_⟩
  · intro hz
    have he := congrArg (fun v : b.KFinite => v.val 1)
      (LinearMap.congr_fun hz (⟨ψ, hψ⟩ : V))
    simp [T, ψ] at he
  · constructor
    · intro k f
      let ku : Matrix.unitaryGroup (Fin 1) ℂ := ⟨k.val.val, k.2⟩
      have hk : Unitary.toUnits ku = k.val := Units.ext rfl
      have hf : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear 1 ℂ) k.val f.val ∈ V := by
        rw [← hk, ← kFiniteRep_apply_coe]
        exact (complexStandardRep 1 [d] ku f).property
      refine ⟨hf, Subtype.ext ?_⟩
      change Whittaker.rightTranslation ℂ (Langlands.GeneralLinear 1 ℂ) k.val f.val =
        (b.gkRep ku (T f)).val
      rw [Block.gkRep, kFiniteRep_apply_coe, hk]
      rfl
    · intro X f
      have hf : rightDerivative (matrixModel ℂ 1) X f.val ∈ V := by
        rw [← kFiniteLie_one_tmul_apply_coe]
        exact (complexStandardLie 1 [d] (1 ⊗ₜ X) f).property
      refine ⟨hf, Subtype.ext ?_⟩
      change rightDerivative (matrixModel ℂ 1) X f.val = (b.gkLie (1 ⊗ₜ X) (T f)).val
      rw [Block.gkLie, kFiniteLie_one_tmul_apply_coe]
      rfl

private def phaseUnit (k : ℤ) (θ : ℝ) : ℂˣ :=
  Units.mk0 (expMode k θ) (Complex.exp_ne_zero _)

private theorem phaseUnit_norm (k : ℤ) (θ : ℝ) : ‖(phaseUnit k θ : ℂ)‖ = 1 := by
  simp [phaseUnit, expMode, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

variable {n : ℕ} {i j : Fin n}

private theorem blockU_diagonalCircle_mul (hij : j.val = i.val + 1)
    (hp : (i : ℕ) + 2 ≤ n) (θ : ℝ) (k : Matrix.unitaryGroup (Fin 2) ℂ) :
    Unitary.toUnits (ComplexBlock.blockU i hp (diagonalCircle θ * k)) =
      Iwasawa.diagonalUnits (adjacentDiagonal ℂ i j (phaseUnit 1 θ) (phaseUnit (-1) θ)) *
        Unitary.toUnits (ComplexBlock.blockU i hp k) := by
  let a : Fin 2 → ℂˣ := ![phaseUnit 1 θ, phaseUnit (-1) θ]
  have ha : Unitary.toUnits (diagonalCircle θ) = Iwasawa.diagonalUnits a := by
    apply Units.ext
    rw [Iwasawa.diagonalUnits_val]
    funext l
    fin_cases l <;> rfl
  have h0 : ComplexBlock.pos i hp 0 = i := by
    apply Fin.ext
    simp [ComplexBlock.pos_val]
  have h1 : ComplexBlock.pos i hp 1 = j := by
    apply Fin.ext
    simpa [ComplexBlock.pos_val] using hij.symm
  have hdiag : ComplexBlock.blockDiag i hp a = adjacentDiagonal ℂ i j (phaseUnit 1 θ) (phaseUnit (-1) θ) := by
    funext l
    simp [ComplexBlock.blockDiag, adjacentDiagonal, h0, h1, a]
  rw [← ComplexBlock.block_toUnits, map_mul, ha, map_mul, ComplexBlock.block_diagonalUnits,
    ComplexBlock.block_toUnits, hdiag]

private theorem complex_adjacentDiagonal_circle_character (d : Fin n → ComplexCharacterData)
    (s : Fin n → ℂ) (hne : i ≠ j) (θ : ℝ) :
    characterInducingMultiplier (B := singletons n) (complexSingletonChar d) s
      (singletonLevi ℂ (adjacentDiagonal ℂ i j (phaseUnit 1 θ) (phaseUnit (-1) θ))) =
        expMode ((d i).weight - (d j).weight) θ := by
  let a := adjacentDiagonal ℂ i j (phaseUnit 1 θ) (phaseUnit (-1) θ)
  have hdet (t : ℂˣ) : Matrix.GeneralLinearGroup.det
      (GeneralLinear.scalar t : Langlands.GeneralLinear 1 ℂ) = t := by
    simp [GeneralLinear.scalar, Matrix.GeneralLinearGroup.det_scalar]
  have hn (k : Fin n) : ‖(a k : ℂ)‖ = 1 := by
    by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp [a, adjacentDiagonal, hki, hkj, hne.symm, phaseUnit_norm]
  have hind : inducingCharacter (singletons n) s (singletonLevi ℂ a) = 1 := by
    unfold inducingCharacter
    apply Finset.prod_eq_one
    intro k _
    have habs : normalizedDeterminantAbs ℂ 1 (GeneralLinear.scalar (a k)) = 1 := by
      change normalizedAbsUnits ℂ (Matrix.GeneralLinearGroup.det
        (GeneralLinear.scalar (a k) : Langlands.GeneralLinear 1 ℂ)) = 1
      apply Units.ext
      apply NNReal.coe_injective
      change (((normalizedAbsUnits ℂ (Matrix.GeneralLinearGroup.det
        (GeneralLinear.scalar (a k) : Langlands.GeneralLinear 1 ℂ)) : ℝ≥0ˣ) : ℝ≥0) : ℝ) = 1
      rw [hdet, normalizedAbsUnits_apply, hn, one_pow]
    simp [singletonLevi_apply, habs]
  rw [characterInducingMultiplier, hind, one_mul]
  have hχ (k : Fin n) : (complexSingletonChar d k ((singletonLevi ℂ a) k) : ℂ) =
      (d k).character (a k) := by
    simp [complexSingletonChar, singletonLevi_apply, hdet]
  change (∏ k : Fin n, (complexSingletonChar d k ((singletonLevi ℂ a) k) : ℂ)) = _
  simp_rw [hχ]
  have hprod : ∏ k : Fin n, ((d k).character (a k) : ℂ) =
      ((d i).character (phaseUnit 1 θ) : ℂ) * (d j).character (phaseUnit (-1) θ) := by
    calc
      _ = ∏ k ∈ ({i, j} : Finset (Fin n)), ((d k).character (a k) : ℂ) := by
        symm
        apply Finset.prod_subset (Finset.subset_univ _)
        intro k _ hk
        have hki : k ≠ i := fun h => hk (by simp [h])
        have hkj : k ≠ j := fun h => hk (by simp [h])
        simp [a, adjacentDiagonal, hki, hkj]
      _ = _ := by simp [a, adjacentDiagonal, Finset.prod_insert, hne, hne.symm]
  have hphase (k : Fin n) (w : ℤ) : ((d k).character (phaseUnit w θ) : ℂ) =
      expMode (w * (d k).weight) θ := by
    rw [(d k).character_eq, phaseUnit_norm, Complex.ofReal_one, div_one, Complex.one_cpow, mul_one]
    change expMode w θ ^ (d k).weight = _
    rw [expMode, expMode, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [hprod, hphase, hphase, ← Pi.mul_apply, expMode_add]
  simp [sub_eq_add_neg]

private theorem complex_adjacentSwap_integral_eq_chart (hij : j.val = i.val + 1)
    (μ : Measure ℂ) (f : Langlands.GeneralLinear n ℂ → ℂ) (g : Langlands.GeneralLinear n ℂ) :
    (∫ x, adjacentSwapIntegrand ℂ i j f g x ∂(Measure.pi fun _ => μ)) =
      ∫ z, f (adjacentSignedChart ℂ i j (by omega) z * g) ∂μ := by
  let := adjacentSwapCoordinatesUnique hij
  let e := MeasurableEquiv.funUnique (InversionCoordinates (singletons n) (Equiv.swap i j)) ℂ
  have he : MeasurePreserving e (Measure.pi fun _ => μ) μ :=
    measurePreserving_adjacentSwapCoordinate ℂ hij μ
  have hfun : adjacentSwapIntegrand ℂ i j f g =
      (fun z => f (adjacentSignedChart ℂ i j (by omega) z * g)) ∘ e := by
    funext x
    simp only [adjacentSwapIntegrand, Function.comp_apply,
      inv_weyl_mul_inversionRadical_adjacent ℂ hij]
    rfl
  rw [hfun]
  exact he.integral_comp' (fun z : ℂ => f (adjacentSignedChart ℂ i j (by omega) z * g))

private theorem exists_differentiable_complex_adjacentSwapIntegral_of_weight
    {π : Blocks ℂ (singletons n)} (d : Fin n → ComplexCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (complexSingletonChar d a g : ℂ) * v.val 1)
    (hij : j.val = i.val + 1) (μ : AdditiveHaarMeasure ℂ)
    (f : ∀ s : Fin n → ℂ, inducedKFinite π s)
    (hflat : ∀ (s : Fin n → ℂ) (k : unitaryCompact ℂ n), (f s).val k.val = (f 0).val k.val)
    (k : Matrix.unitaryGroup (Fin n) ℂ) :
    let u := fun s : Fin n → ℂ => s i - s j + (d i).exponent - (d j).exponent
    ∃ G : (Fin n → ℂ) → ℂ, Differentiable ℂ G ∧ ∀ s, 0 < (u s).re →
      G s = chartRegularizer ((d i).weight - (d j).weight).natAbs (u s) *
        ∫ x, adjacentSwapIntegrand ℂ i j (f s).val (Unitary.toUnits k) x
          ∂(Measure.pi fun _ => μ.measure) := by
  let u := fun s : Fin n → ℂ => s i - s j + (d i).exponent - (d j).exponent
  let g : Langlands.GeneralLinear n ℂ := Unitary.toUnits k
  let ℓ := (d i).weight - (d j).weight
  have hp : (i : ℕ) + 2 ≤ n := by omega
  have hne : i ≠ j := by omega
  let w := inducedRep π 0 k (f 0)
  let φ := ComplexBlock.restrictLin i hp w.val
  have hcont : Continuous φ := (ComplexBlock.contMDiff_restrictLin i hp w.2.1.1).continuous
  have hfin := ComplexBlock.restrictLin_mem_kFiniteVectors i hp w.2.2
  obtain ⟨P, hP⟩ := UnitaryFinitePolynomial.exists_mvPolynomial_of_mem_kFiniteVectors
    hcont hfin 1
  simp only [one_mul] at hP
  have hφ (x : Matrix.unitaryGroup (Fin 2) ℂ) :
      φ (Unitary.toUnits x) = (f 0).val (Unitary.toUnits (ComplexBlock.blockU i hp x) * g) := by
    change w.val (ComplexBlock.block i hp (Unitary.toUnits x)) = _
    rw [ComplexBlock.block_toUnits]
    rfl
  have hweight (z : ℂ) (θ : ℝ) :
      MvPolynomial.eval (UnitaryFinitePolynomial.coordValue (diagonalCircle θ * chartCompact z)) P =
        expMode ℓ θ * MvPolynomial.eval (UnitaryFinitePolynomial.coordValue (chartCompact z)) P := by
    rw [← hP, ← hP, hφ, hφ, blockU_diagonalCircle_mul hij hp, mul_assoc,
      inducedKFinite_apply_diagonalUnits (complexSingletonChar d) hχ,
      complex_adjacentDiagonal_circle_character d 0 hne]
  obtain ⟨H, hH, hEq⟩ := ComplexRankOneChart.exists_differentiable_compactChartIntegral_of_weight
    P ℓ hweight
  let c := Measure.addHaarScalarFactor μ.measure (volume : Measure ℂ)
  have hμ : μ.measure = c • volume := Measure.isAddLeftInvariant_eq_smul _ _
  have hu : Differentiable ℂ u := by fun_prop
  refine ⟨fun s => (c : ℂ) * H (u s), (hH.comp hu).const_mul _, fun s hs => ?_⟩
  let V := fun z : ℂ => (f s).val (adjacentSignedChart ℂ i j hne z * g)
  have heval (z : ℂ) :
      V z = swapRadial (u s) z * MvPolynomial.eval (UnitaryFinitePolynomial.coordValue (chartCompact z)) P := by
    have hk : Unitary.toUnits (ComplexBlock.blockU i hp (chartCompact z)) * g ∈ unitaryCompact ℂ n :=
      (unitaryCompact ℂ n).mul_mem (ComplexBlock.blockU i hp (chartCompact z)).2 k.2
    have he := hflat s ⟨_, hk⟩
    change (f s).val (Unitary.toUnits (ComplexBlock.blockU i hp (chartCompact z)) * g) = _ at he
    dsimp only [V]
    rw [eval_adjacentSignedChart_complex d hχ hij hp, he, ← hP, hφ]
  have hcon := (hEq (u s) hs).2
  simp_rw [← heval] at hcon
  change (c : ℂ) * H (u s) = chartRegularizer ℓ.natAbs (u s) *
    ∫ x, adjacentSwapIntegrand ℂ i j (f s).val g x ∂(Measure.pi fun _ => μ.measure)
  rw [hcon, complex_adjacentSwap_integral_eq_chart hij, hμ,
    integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  change _ = _ * ((c : ℂ) * ∫ z, V z)
  ring

/-- The complex singleton swap has an unnormalized presentation with the
reciprocal Gamma denominator indexed by the full character weight difference. -/
theorem exists_complex_adjacentPresentation_of_weight (hij : j.val = i.val + 1)
    {π : Blocks ℂ (singletons n)} (d : Fin n → ComplexCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (complexSingletonChar d a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (complexSingletonChar d a x : ℂ)) ∈ (π a).space)
    (μ : AdditiveHaarMeasure ℂ) :
    ∃ P : MeromorphicFamily π (permutedBlocks (adjacentPerm i j) π) id
        (permutedParameter (adjacentPerm i j)),
      IsUnnormalizedPresentation μ (adjacentPerm i j) π P ∧
        P.den = fun s => chartRegularizer ((d i).weight - (d j).weight).natAbs
          (s i - s j + (d i).exponent - (d j).exponent) := by
  classical
  have hji : j ≠ i := by omega
  let u : (Fin n → ℂ) → ℂ := fun s => s i - s j + (d i).exponent - (d j).exponent
  have hu : Differentiable ℂ u :=
    (((differentiable_apply i).sub (differentiable_apply j)).add_const _).sub_const _
  let C : Set (Fin n → ℂ) := {s | 0 < (u s).re}
  have hC : IsOpen C := isOpen_lt continuous_const (Complex.continuous_re.comp hu.continuous)
  let s₀ : Fin n → ℂ := fun k => if k = i then 1 - (d i).exponent + (d j).exponent else 0
  have hs₀ : s₀ ∈ C := by
    change 0 < (s₀ i - s₀ j + (d i).exponent - (d j).exponent).re
    simp only [s₀, hji, ↓reduceIte]
    ring_nf
    simp
  have hA : ∀ s ∈ C, ∃ A : InducedMap π s (permutedBlocks (adjacentPerm i j) π)
      (permutedParameter (adjacentPerm i j) s),
      IsIntertwiningIntegral μ (adjacentPerm i j) π s A :=
    fun s hs => exists_adjacentIntertwining hij (complexSingletonChar d) hχ hχmem μ
      (complex_integral_comp_mul μ) fun f g => complex_adjacent_dominated d hχ hij μ hs f g
  let A (s : Fin n → ℂ) : InducedMap π s (permutedBlocks (adjacentPerm i j) π)
      (permutedParameter (adjacentPerm i j) s) :=
    if hs : s ∈ C then (hA s hs).choose else 0
  have hAspec (s : Fin n → ℂ) (hs : s ∈ C) : IsIntertwiningIntegral μ (adjacentPerm i j) π s (A s) := by
    simp only [A, hs, ↓reduceDIte]
    exact (hA s hs).choose_spec
  let den (s : Fin n → ℂ) := chartRegularizer ((d i).weight - (d j).weight).natAbs (u s)
  have hden : Differentiable ℂ den :=
    Complex.differentiable_one_div_Gamma.comp (hu.add_const _)
  have hden_ne (s : Fin n → ℂ) (hs : s ∈ C) : den s ≠ 0 :=
    complex_chartRegularizer_ne_zero _ hs
  have hG : ∀ (f : inducedKFinite π 0) (k : unitaryCompact ℂ n), ∃ G : (Fin n → ℂ) → ℂ,
      Differentiable ℂ G ∧ ∀ s ∈ C, G s = den s *
        kRestriction _ ((A s).1 (borelFlatWeight.shift (complexSingletonChar d) hχ hχmem 0 s f)) k := by
    intro f k
    obtain ⟨G, hGd, hGs⟩ := exists_differentiable_complex_adjacentSwapIntegral_of_weight d hχ hij μ
      (fun s => borelFlatWeight.shift (complexSingletonChar d) hχ hχmem 0 s f)
      (fun s k' => by
        have h1 := congrFun (FlatWeight.kRestriction_shift (complexSingletonChar d)
          borelFlatWeight hχ hχmem 0 s f) k'
        have h2 := congrFun (FlatWeight.kRestriction_shift (complexSingletonChar d)
          borelFlatWeight hχ hχmem 0 0 f) k'
        exact h1.trans h2.symm)
      (compactToUnitary k)
    refine ⟨G, hGd, fun s hs => ?_⟩
    rw [hGs s hs]
    congr 1
    rw [kRestriction_apply, ← ((hAspec s hs) _ _).2, toUnits_compactToUnitary]
    rfl
  obtain ⟨P, hPden, hPval⟩ := exists_meromorphicFamily_of_continuation
    (χ := complexSingletonChar d) (χ' := fun k => complexSingletonChar d ((adjacentPerm i j)⁻¹ k))
    (h := borelFlatWeight) (h' := borelFlatWeight) (hχ := hχ) (hχmem := hχmem)
    (hχ' := fun k => hχ ((adjacentPerm i j)⁻¹ k)) (hχ'mem := fun k => hχmem _)
    (θ' := permutedParameter (adjacentPerm i j)) (fun k => differentiable_apply _) hC
    ⟨s₀, hs₀⟩ A hden hden_ne hG
  refine ⟨P, ⟨((d j).exponent - (d i).exponent).re, fun s hs => ?_⟩, hPden⟩
  have hsC : s ∈ C := by
    have h := hs _ (mem_permutationInversions_adjacentPerm hij)
    change 0 < (s i - s j + (d i).exponent - (d j).exponent).re
    simp only [Complex.sub_re, Complex.add_re] at h ⊢
    linarith
  refine ⟨?_, ?_⟩
  · change P.den s ≠ 0
    rw [hPden]
    exact hden_ne s hsC
  · rw [hPval s hsC]
    exact hAspec s hsC

/-- The normalized complex adjacent swap for tempered singleton blocks is regular on
the closed half-plane of their inversion difference. -/
def ComplexSingletonAdjacentHolomorphy : Prop :=
  ∀ (a : ℂˣ) (n : ℕ) (π : Blocks ℂ (singletons n)),
    (∀ k, (π k).IsIrreducibleAdmissible ∧ IsTemperedBlock complexParameterSystem (π k)) →
    ∀ (i j : Fin n), j.val = i.val + 1 →
      ∀ s : Fin n → ℂ, 0 ≤ (s i - s j).re →
        IsNormalizedHolomorphicAt complexParameterSystem a (adjacentPerm i j) π s

/-- The full weight in the complex chart regularizer agrees with the Gamma
shift of the reciprocal local factor of the singleton pair. -/
theorem complexSingletonAdjacentHolomorphy : ComplexSingletonAdjacentHolomorphy := by
  intro a n π hπ i j hij s hs
  choose d hmem hχ using fun k => exists_complexCharacterData_of_block (π k) (hπ k).1
  let σ := adjacentPerm i j
  let ds (k : Fin n) : List complexParameterSystem.Param := [d k]
  let ℓ := (d i).weight - (d j).weight
  let u (t : Fin n → ℂ) := t i - t j + (d i).exponent - (d j).exponent
  have hds : IsBlockParameters complexParameterSystem π ds := fun k =>
    isComplexLanglandsParameter_singleton_of_mem (π k) (d k) (hmem k)
  have htemp := complexBlockParameters_tempered (fun k => (hπ k).1) (fun k => (hπ k).2) hds
  have hinv : permutationInversions n σ = {(i, j)} := permutationInversions_adjacentSwap hij.symm
  have hcone : ∀ ij ∈ permutationInversions n σ, 0 ≤ (s ij.1 - s ij.2).re := by
    rw [hinv]
    intro ij hij'
    obtain rfl := Finset.mem_singleton.mp hij'
    exact hs
  obtain ⟨U, hU, hUden⟩ := exists_complex_adjacentPresentation_of_weight hij d hχ hmem
    (complexParameterSystem.selfDualMeasure a)
  let e (t : Fin n → ℂ) : ℂ :=
    complexParameterSystem.pairEpsilon (ds i) ((ds j).map complexParameterSystem.dual) a (t i - t j)
  let c (t : Fin n → ℂ) := (2 : ℂ)⁻¹ * (2 * (Real.pi : ℂ)) ^ (u t + (ℓ.natAbs : ℂ) / 2) * e t
  have hu : Differentiable ℂ u :=
    (((differentiable_apply i).sub (differentiable_apply j)).add_const _).sub_const _
  have he : Differentiable ℂ e := (complexPairEpsilon_differentiable a _ _).comp
    ((differentiable_apply i).sub (differentiable_apply j))
  have hpow : Differentiable ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ z) :=
    differentiable_id.const_cpow (.inl
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hpow' : Differentiable ℂ (fun t =>
      (2 * (Real.pi : ℂ)) ^ (u t + (ℓ.natAbs : ℂ) / 2)) := hpow.comp (hu.add_const _)
  have hc : Differentiable ℂ c := (hpow'.const_mul _).mul he
  refine normalizedHolomorphicAt_of_den_factor hds hU hc (fun t => ?_)
    ((complexNormalizingFactors_ne_zero_of_tempered σ ds s htemp.2).1 hcone)
  rw [hUden, normalizingDenominator, hinv, Finset.prod_singleton]
  change (complexPairLFactor [d i] [(d j).inverse]).denominator (t i - t j) * e t =
    chartRegularizer ℓ.natAbs (u t) * c t
  rw [complexPairLFactor, show complexPairBlocks [d i] [(d j).inverse] =
    [(d i).mul (d j).inverse] from rfl, complexLFactor_singleton]
  change (Complex.Gammaℂ (t i - t j + (((d i).mul (d j).inverse).exponent +
    (((d i).mul (d j).inverse).weight.natAbs : ℂ) / 2)))⁻¹ * e t = _
  have hw : ((d i).mul (d j).inverse).weight = ℓ := by
    change (d i).weight + -(d j).weight = _
    rfl
  have harg : t i - t j + (((d i).mul (d j).inverse).exponent +
      (((d i).mul (d j).inverse).weight.natAbs : ℂ) / 2) = u t + (ℓ.natAbs : ℂ) / 2 := by
    rw [hw]
    change t i - t j + (((d i).exponent + -(d j).exponent) + _) = _
    dsimp [u]
    ring
  rw [harg, Complex.Gammaℂ, mul_inv, mul_inv, ← Complex.cpow_neg, neg_neg]
  unfold chartRegularizer c
  ring

end Langlands.NormalizedIntertwining.Archimedean
