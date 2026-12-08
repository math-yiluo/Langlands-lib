import Langlands.Representation.Archimedean.ComplexTemperedStandardIrreducibleProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexDiscreteSeriesAdjacentHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonNormalizedSwap
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesAdjacentHolomorphy

/-!
# Adjacent exchange of complex discrete series above `-1`

The full weight regularizer of the unnormalized singleton integral cancels its Gamma
denominator in the normalizing factor. The remaining normalization denominator is
nonzero when `1 + Re(s_i - s_j) > 0`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean BlockShape
open ComplexRankOneMoments (chartRegularizer)
open scoped TensorProduct Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

private theorem complexParameter_singleton_of_character_mem (b : Block ℂ 1)
    (d : ComplexCharacterData)
    (hd : (fun g => (d.character (Matrix.GeneralLinearGroup.det g) : ℂ)) ∈ b.space) :
    IsComplexLanglandsParameter b [d] := by
  let V := kFiniteFunctions (complexStandardModule 1 [d]) (unitaryCompact ℂ 1)
  let ψ (g : Langlands.GeneralLinear 1 ℂ) := (d.character (Matrix.GeneralLinearGroup.det g) : ℂ)
  have hV : V ≤ b.KFinite := by
    intro f hf
    refine ⟨?_, hf.2⟩
    have he : f = f 1 • ψ := by
      funext g
      have h := hf.1.2 (fun _ : Fin 1 => Matrix.GeneralLinearGroup.det g) 1 1
      have hdiag : Iwasawa.diagonalUnits (fun _ : Fin 1 => Matrix.GeneralLinearGroup.det g) = g := by
        apply Units.ext
        ext k l
        fin_cases k
        fin_cases l
        simp [Iwasawa.diagonalUnits_val]
      simpa [hdiag, principalSeriesCharacter, complexPositionCharacter, ψ, mul_comm] using h
    rw [he]
    exact b.space.smul_mem _ hd
  let T := Submodule.inclusion hV
  let _ : Nontrivial V := (complexTemperedStandardIrreducible 1 [d] rfl (by simp)).1
  refine ⟨rfl, by simp [IsComplexLanglandsOrdered], T, ?_, ?_⟩
  · intro hzero
    obtain ⟨v, w, hvw⟩ := exists_pair_ne V
    apply hvw
    apply Subtype.ext
    change (T v).val = (T w).val
    rw [hzero, LinearMap.zero_apply, LinearMap.zero_apply]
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

/-- The exchange of adjacent complex discrete series is regular wherever
`-1 < Re(s_i - s_j)`. -/
theorem complexDiscreteSeries_adjacent_holomorphicAt :
    ComplexDiscreteSeriesAdjacentHolomorphyStatement := by
  intro a N B δ hδ i j hij s hs
  have hsize (k : Fin B.length) : B.size k = 1 := by
    obtain ⟨_, _, d, hd, _, _⟩ := hδ k
    have hlen : IsComplexLanglandsParameter (δ k) [d] := hd
    exact hlen.1.symm
  have hB := eq_singletons_of_size_one hsize
  subst B
  choose d hmem hχ using fun k => exists_complexCharacterData_of_block (δ k) (hδ k).1
  let σ := adjacentPerm i j
  let ds (k : Fin N) : List complexParameterSystem.Param := [d k]
  let ℓ := (d i).weight - (d j).weight
  let u (t : Fin N → ℂ) := t i - t j + (d i).exponent - (d j).exponent
  have hds : IsBlockParameters complexParameterSystem δ ds := fun k =>
    complexParameter_singleton_of_character_mem (δ k) (d k) (hmem k)
  have hzero (k : Fin N) : (d k).exponent.re = 0 := by
    obtain ⟨_, _, x, hx, hxd, _⟩ := hδ k
    have hp : [x].Perm [d k] := complexLanglandsParameter_perm (hδ k).1 hx (hds k)
    have he := List.mem_singleton.mp (hp.mem_iff.mp (List.mem_singleton_self x))
    rw [← he]
    exact hxd
  have hinv : permutationInversions N σ = {(i, j)} := permutationInversions_adjacentSwap hij.symm
  have hnum : normalizingNumerator complexParameterSystem σ ds s ≠ 0 := by
    rw [normalizingNumerator, hinv, Finset.prod_singleton]
    change (complexPairLFactor [d i] [(d j).inverse]).denominator (1 + s i - s j) ≠ 0
    apply complexPairLFactorRightHalfPlaneRegularity
    intro x hx y hy
    rw [List.mem_singleton] at hx hy
    subst x
    subst y
    change 0 < (1 + s i - s j).re + (d i).exponent.re + (-(d j).exponent).re
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.neg_re, hzero,
      add_zero, neg_zero]
    simp only [Complex.sub_re] at hs
    linarith only [hs]
  obtain ⟨U, hU, hUden⟩ := exists_complex_adjacentPresentation_of_weight hij d hχ hmem
    (complexParameterSystem.selfDualMeasure a)
  let e (t : Fin N → ℂ) : ℂ :=
    complexParameterSystem.pairEpsilon (ds i) ((ds j).map complexParameterSystem.dual) a (t i - t j)
  let c (t : Fin N → ℂ) : ℂ := (2 : ℂ)⁻¹ * (2 * (Real.pi : ℂ)) ^ (u t + (ℓ.natAbs : ℂ) / 2) * e t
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
  refine normalizedHolomorphicAt_of_den_factor hds hU hc (fun t => ?_) hnum
  rw [hUden, normalizingDenominator, hinv, Finset.prod_singleton]
  change (complexPairLFactor [d i] [(d j).inverse]).denominator (t i - t j) * e t =
    chartRegularizer ℓ.natAbs (u t) * c t
  rw [complexPairLFactor, show complexPairBlocks [d i] [(d j).inverse] =
    [(d i).mul (d j).inverse] from rfl, complexLFactor_singleton]
  change (Complex.Gammaℂ (t i - t j + (((d i).mul (d j).inverse).exponent +
    (((d i).mul (d j).inverse).weight.natAbs : ℂ) / 2)))⁻¹ * e t = _
  have hw : ((d i).mul (d j).inverse).weight = ℓ := rfl
  have harg : t i - t j + (((d i).mul (d j).inverse).exponent +
      (((d i).mul (d j).inverse).weight.natAbs : ℂ) / 2) = u t + (ℓ.natAbs : ℂ) / 2 := by
    rw [hw]
    change t i - t j + (((d i).exponent + -(d j).exponent) + _) = _
    dsimp [u]
    ring
  rw [harg, Complex.Gammaℂ, mul_inv, mul_inv, ← Complex.cpow_neg, neg_neg]
  unfold chartRegularizer c
  ring

/-- The normalized complex adjacent exchange is holomorphic throughout the half-plane above `−1`. -/
theorem complexDiscreteSeriesAdjacentHolomorphy :
    ComplexDiscreteSeriesAdjacentHolomorphyStatement :=
  complexDiscreteSeries_adjacent_holomorphicAt

/-- The complex case of adjacent discrete series holomorphy in the open unit strip. -/
theorem complexDiscreteSeriesAdjacentOpenStripHolomorphy :
    DiscreteSeriesAdjacentHolomorphyFor ℂ complexParameterSystem := by
  intro a N B δ hδ i j hij s hs _
  exact complexDiscreteSeries_adjacent_holomorphicAt a N B δ hδ i j hij s hs

end Langlands.NormalizedIntertwining.Archimedean
