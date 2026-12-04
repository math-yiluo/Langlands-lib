import Langlands.Global.AdelicLeviPairingSquareIntegrableKernel
import Langlands.Global.AdelicLeviTwistedPairingSquareIntegrableConvergenceStatement
import Langlands.Global.AdelicRelativeTruncationRapidDecayProof

/-! # Convergence of the Levi integral of square-integrable forms near `ω = 0`

This module proves `LeviTwistedTruncatedInnerProductSquareIntegrableConvergenceStatement`: for
`φ`, `ψ ∈ 𝒜²_Q` and `T` beyond the rapid-decay threshold, the Levi integral
`∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk` with the central exponents `x = x' = ρ_Q` converges
absolutely for `ω` in a set `W ∋ 0` that is open in every system of linear coordinates of
`𝔞_{0,ℂ}^*`. The proof derives the statement from the rapid decay of relative truncations
(`RelativeTruncationRapidDecayStatement`) and applies the theorem `relativeTruncationRapidDecay`.

Lapid 2011, §5.2 (p.320), states the convergence and gives no proof. The exponents behind it are
those of the constant terms of square-integrable forms: Lapid normalizes them by the half modulus
(§2, (1), p.311), so an exponent `λ` of the ordinary action of `A_R` is `λ = μ + ρ_R`, and every
normalized exponent `μ` has real part `∑_{α ∈ Δ_R^Q} c_α α` with all `c_α < 0`
(Mœglin–Waldspurger I.4.11, pp.74–77, as used in the proof of Lemma 6, Lapid 2011, §6, p.322).
See the paired Markdown file for the proof implemented here. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal Pointwise

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  PositiveRealTorus ArthurParabolicSpaces AdelicSiegelFactors
  Langlands.LinearAlgebra.RationalSpan Langlands.Automorphic.GroupSchemeFunctions

set_option maxHeartbeats 1600000 in
/-- **Lapid 2011, §5.2: the Levi integral of square-integrable forms converges near
`ω = 0`**, from the rapid decay of relative truncations
(`RelativeTruncationRapidDecayStatement`). The threshold `c₀` is the one of
`relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay`. The set `W` is the set of the `ω`
with `|Re ⟨ω, v⟩| < ε_R` for `v` in the finite set `S_{v,R} ⊆ 𝔞_0` of
`exists_integrable_leviPairing_of_squareIntegrable`, for all standard parabolic subgroups `R ⊊ Q`;
the term `R = Q` is integrable for every `ω` (`integrable_leviPairing_self_of_eq`). -/
theorem leviTwistedTruncatedInnerProductSquareIntegrableConvergence_of_rapidDecay
    (h : RelativeTruncationRapidDecayStatement) :
    LeviTwistedTruncatedInnerProductSquareIntegrableConvergenceStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν D hρ K hKmax hK₀ hKstd hKpos N d rho hsmooth hcalc hrho
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨c₀, hc₀⟩ := relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay h hG hi hν D hρ
    hKmax hK₀ hKstd hKpos rho hsmooth hrho
  refine ⟨c₀, fun S μM hμM n e β hβc hβs φ ψ hφ hψ Tp hTp => ?_⟩
  classical
  have := hμM
  have hSQ : S.1 ⊆ simpleFinset ν hG hi := Finset.mem_powerset.mp S.2
  have hJ := (finsetIndex_val_eq hG hi hν hSQ).symm
  -- the terms of the standard parabolic subgroups `R ⊊ Q`
  have hproper : ∀ SR : ↥(S.1.powerset.erase S.1), ∃ ε : ℝ, 0 < ε ∧ ∃ Sv : Finset (V T),
      ∀ ω : V T →ₗ[ℝ] ℂ, (∀ v ∈ Sv, |(ω v).re| ≤ ε) →
      Integrable (fun z : K × LeftCosetSpace
          (leviParabolicRationalSubgroup i ν (SR.1 : Set (characterLattice T))
            (S.1 : Set (characterLattice T))) =>
        (β (parameterCoordinates F _ e (characterLog F _
            (map F _ _ (Standard.leviToParabolic i ν (S.1 : Set (characterLattice T)))
              z.2.out))) : ℂ) *
          parameterPower F _ (-(halfModulusParameter F _ +
              parameterConj F _ (halfModulusParameter F _)))
            (map F _ _ (Standard.leviToParabolic i ν (S.1 : Set (characterLattice T))) z.2.out) *
          leviPairingKernel hG hi D hK₀ hρ SR.1 S.1 Tp ω φ ψ
            (map F _ G (Standard.parabolicHom i ν (S.1 : Set (characterLattice T)))
              (map F _ _ (Standard.leviToParabolic i ν (S.1 : Set (characterLattice T)))
                z.2.out)) (z.1 : AdelicGroupPoints F G))
        ((compactHaarProbability F G K hK₀.isCompact).prod
          (leviParabolicQuotientMeasure i ν (SR.1 : Set (characterLattice T))
            (S.1 : Set (characterLattice T)) μM)) := fun SR =>
    exists_integrable_leviPairing_of_squareIntegrable hG hi hν D hK₀ hρ rho hsmooth hrho hKmax hSQ
      (Finset.mem_powerset.mp (Finset.mem_of_mem_erase SR.2)) (Finset.ne_of_mem_erase SR.2) Tp
      (fun φ' hφ' => hc₀ SR.1 ((Finset.mem_powerset.mp (Finset.mem_of_mem_erase SR.2)).trans hSQ)
        φ' hφ' Tp hTp)
      (S.1 : Set (characterLattice T)) hJ hφ hψ μM e hβc hβs
      (-(halfModulusParameter F _ + parameterConj F _ (halfModulusParameter F _)))
  choose ε hε Sv hSv using hproper
  refine ⟨{ω | ∀ SR : ↥(S.1.powerset.erase S.1), ∀ v ∈ Sv SR, |(ω v).re| < ε SR},
    fun m c => ?_, ?_, fun ω hω SR hSR => ?_⟩
  · -- `W` is open in linear coordinates
    have hset : c ⁻¹' {ω | ∀ SR : ↥(S.1.powerset.erase S.1), ∀ v ∈ Sv SR, |(ω v).re| < ε SR} =
        ⋂ SR : ↥(S.1.powerset.erase S.1), ⋂ v : ↥(Sv SR),
          {z : Fin m → ℂ | |(c z v.val).re| < ε SR} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
    rw [hset]
    refine isOpen_iInter_of_finite fun SR => isOpen_iInter_of_finite fun v => ?_
    let Lv : (Fin m → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun z => c z v.val
        map_add' := fun z w => by simp
        map_smul' := fun a z => by simp }
    exact isOpen_lt (continuous_abs.comp
      (Complex.continuous_re.comp Lv.continuous_of_finiteDimensional)) continuous_const
  · -- `0 ∈ W`
    intro SR v _
    simp only [LinearMap.zero_apply, Complex.zero_re, abs_zero]
    exact hε SR
  · -- convergence on `W`
    by_cases hSRQ : SR = S.1
    · subst hSRQ
      have hint := integrable_leviPairing_self_of_eq hG hi hν D hK₀ hρ rho hsmooth hrho
        (K.comap (ofInfinite F G).toMonoidHom) hSQ Tp
        (fun φ' hφ' => hc₀ S.1 hSQ φ' hφ' Tp hTp) (S.1 : Set (characterLattice T)) hJ hφ.1 hψ.1
        μM e hβc hβs
        (-(halfModulusParameter F _ + parameterConj F _ (halfModulusParameter F _))) ω
      refine hint.congr (Filter.Eventually.of_forall fun z => ?_)
      simp only [leviTwistedPairingIntegrand, leviPairingKernel]
      ring
    · have hmem : SR ∈ S.1.powerset.erase S.1 := Finset.mem_erase.mpr ⟨hSRQ, hSR⟩
      have hint := hSv ⟨SR, hmem⟩ ω fun v hv => (hω ⟨SR, hmem⟩ v hv).le
      refine hint.congr (Filter.Eventually.of_forall fun z => ?_)
      simp only [leviTwistedPairingIntegrand, leviPairingKernel]
      ring

/-- **Lapid 2011, §5.2: the Levi integral of square-integrable forms converges near
`ω = 0`.** This is
`leviTwistedTruncatedInnerProductSquareIntegrableConvergence_of_rapidDecay` applied to the
rapid decay of relative truncations (`relativeTruncationRapidDecay`). -/
theorem leviTwistedTruncatedInnerProductSquareIntegrableConvergence :
    LeviTwistedTruncatedInnerProductSquareIntegrableConvergenceStatement :=
  leviTwistedTruncatedInnerProductSquareIntegrableConvergence_of_rapidDecay
    relativeTruncationRapidDecay

end Langlands.Global.ArthurTruncation
