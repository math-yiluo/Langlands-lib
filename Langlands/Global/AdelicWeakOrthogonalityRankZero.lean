import Langlands.Global.AdelicTopWavePacketOrthogonality
import Langlands.Global.AdelicLeadingCuspidalInjectivityReduction
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # Weak constant term orthogonality for the zero-dimensional matrix representation -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff ENNReal

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

namespace StandardParabolicFamily

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- A closed representation into `GL₀` forces every standard parabolic index to be full. -/
theorem standardIndex_eq_top_of_rank_zero (fam : StandardParabolicFamily F G)
    (rho : MatrixRepresentation G (Fin 0)) (hrho : IsClosedSubgroup rho)
    (P : StandardIndex F G fam.i fam.ν) : P = fam.top := by
  refine le_antisymm (fam.le_top P) ((fam.le_iff_range_le fam.top P).mpr ?_)
  intro S g _
  let : Subsingleton (S ⟶ G.X) := subsingleton_hom_of_rank_zero rho hrho S
  exact SubgroupFunctor.mem_range.mpr ⟨1, Subsingleton.elim _ _⟩

end StandardParabolicFamily

/-- The orthogonality of weak constant terms to square-integrable inducing forms
for a closed matrix representation of dimension zero. -/
def WavePacketWeakConstantTermRankZeroOrthogonalityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom],
  ∀ (K : Subgroup (AdelicGroupPoints F G)) {d : ℕ}
    (rho : MatrixRepresentation G (Fin 0)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsClosedSubgroup rho →
    ∀ (fam : StandardParabolicFamily F G) (hK : IsIwasawaCompact (fam.p fam.bot) K)
      (Φ : AdelicGroupPoints F G → ℂ),
    IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
    (∀ Θ, IsWavePacket F G K rho hsmooth hcalc Θ →
      ∫ q : RationalQuotient F G, Φ q.out * starRingEnd ℂ (Θ q.out)
        ∂(rationalQuotientHaarMeasure F G) = 0) →
    ∀ (P : StandardIndex F G fam.i fam.ν) (ψ : AdelicGroupPoints F G → ℂ),
      fam.IsWeakConstantTerm hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho P Φ ψ →
      fam.IsSquareIntegrableOrthogonal K hK.isCompact rho hsmooth hcalc P ψ

theorem wavePacketWeakConstantTermRankZeroOrthogonality :
    WavePacketWeakConstantTermRankZeroOrthogonalityStatement := by
  intro F _ _ G _ _ _ K d rho hsmooth hcalc hrho fam hK Φ hΦ horth P ψ hψ φ hφ x hx
  have hP := fam.standardIndex_eq_top_of_rank_zero rho hrho P
  subst P
  have hψΦ := hψ.unique (fam.isWeakConstantTerm_top hΦ)
  let : Subsingleton (AdelicGroupPoints F G) :=
    StandardParabolicFamily.subsingleton_hom_of_rank_zero rho hrho _
  let : Subsingleton (RationalQuotient F G) :=
    (LeftCosetSpace.mk_surjective (rationalSubgroup F G)).subsingleton
  let m := Module.finrank ℝ (RealCharacterParameter F G)
  let e : (Fin m → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G :=
    ambientParameterChart fam.connectedReductive
  let : (spectralMeasure m).IsAddHaarMeasure := by
    unfold spectralMeasure
    refine Measure.IsAddHaarMeasure.smul _ (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)) ?_
    exact ENNReal.pow_ne_top (by simp [Real.pi_pos])
  let bump : ContDiffBump (0 : Fin m → ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let b (z : Fin m → ℝ) := (bump.normed (spectralMeasure m) z : ℂ)
  have hb : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp bump.contDiff_normed
  have hbs : HasCompactSupport b := bump.hasCompactSupport_normed.comp_left Complex.ofReal_zero
  have hProfile (g : AdelicGroupPoints F G) : ambientWavePacketProfile e b g = 1 := by
    rw [Subsingleton.elim g 1]
    simp only [ambientWavePacketProfile, parameterPower, characterLog_one, map_zero,
      Complex.exp_zero, mul_one, b, integral_complex_ofReal,
      bump.integral_normed, Complex.ofReal_one]
  have hφPacket : IsWavePacket F G K rho hsmooth hcalc φ := by
    simpa only [hProfile, one_mul] using fam.isWavePacket_top_ambientProfile_mul hK hφ e hb hbs
  have hzero := horth φ hφPacket
  have hfun : (fun q : RationalQuotient F G => Φ q.out * starRingEnd ℂ (φ q.out)) =
      fun _ => Φ 1 * starRingEnd ℂ (φ 1) := by
    funext q
    rw [Subsingleton.elim q.out 1]
  rw [hfun, integral_const, Complex.real_smul] at hzero
  have hneMass : ((rationalQuotientHaarMeasure F G).real Set.univ : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr fun h => rationalQuotientHaarMeasure_ne_zero F G ?_
    exact Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff isCompact_univ.measure_ne_top).mp h)
  have hproduct := (mul_eq_zero.mp hzero).resolve_left hneMass
  have hconj : φ 1 * starRingEnd ℂ (Φ 1) = 0 := by
    have h := congrArg (starRingEnd ℂ) hproduct
    simpa only [map_mul, map_zero, starRingEnd_apply, star_star, mul_comm] using h
  have hpoint (g : AdelicGroupPoints F G) : φ g * starRingEnd ℂ (ψ g) = 0 := by
    rw [Subsingleton.elim g 1, hψΦ]
    exact hconj
  have hintegrand : fam.squareIntegrablePairingIntegrand K fam.top x φ ψ = 0 :=
    funext fun _ => hpoint _
  simp [hintegrand]

end Langlands.Global
