import Langlands.Stabilization.Local.WeightedCharacters.AdelicComparison
import Langlands.Stabilization.Local.WeightedCharacters.GlobalTransferProof

/-! # Adelic comparison by global transfer on each matching pair -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer Langlands.Shimura.LevelHecke
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Local.WeightedCharacters

open Spectral Descent Coefficient GlobalWeights Finset GlobalWeightedCharacter

universe v w v' w' u m n

namespace TransferIntegral

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : AdelicTwist F G} {V : Finset (FinitePlace F)}
    {W : Type} [Group W] [TopologicalSpace W]
    (H : TransferIntegral.{m,n})

/-- Restrict the central sum to the fixed lifts in the finite transfer sum. -/
lemma stable_eq (s : LeviSeries F W) (b : s.Parameter → ℂ) (h : H.StableTerms s b) :
    centralSum s b = H.D.endoscopic H.B H.O.tree H.measure H.f := by
  obtain ⟨_, e, _, hw, hs, hz⟩ := h
  unfold centralSum GlobalExpansion.endoscopic CentreTranslates.sum
  rw [finsum_eq_sum_of_support_subset _ (s := univ.map e), sum_map]
  · exact sum_congr rfl fun j _ => congrArg₂ (· * ·) (hw j).symm (hs j).symm
  · intro z hne
    by_contra ho
    exact hne (hz z fun ⟨j, hj⟩ => ho (mem_map.mpr ⟨j, mem_univ _, hj⟩))

/-- Pull back the finite linear combination of integrable constituent rows
and evaluate the sum on the ordinary side. -/
lemma ordinary_eq {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} (L : LeviCharacter S V) (a : I → ℂ)
    (h : H.OrdinaryTerms L a) : H.O.ordinary H.measure H.R H.f = L.eval a := by
  obtain ⟨U, e, q, ha, hq, hw, hr⟩ := h
  let J := fun i => a i • L.localValue i
  have hJ : ∀ i ∈ U, Converges L.measures L.r (J i) := by
    intro i _ l
    simpa only [J, Pi.smul_apply, smul_eq_mul, mul_left_comm (a i)] using
      (L.convergence i l).const_mul (a i)
  unfold LeviCharacter.eval
  rw [tsum_eq_sum (s := U)]
  · calc
      _ = value L.measures L.r (∑ i ∈ U, J i) := by
        unfold GlobalWeights.ordinary value
        refine Fintype.sum_equiv e _ _ ?_
        intro l
        rw [← (hq l).integral_comp']
        apply integral_congr_ae
        filter_upwards [hw l, hr l] with x hx hy
        simp only [hx, hy, J, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = _ := by
        rw [value_sum _ _ U J hJ]
        exact sum_congr rfl fun i _ => by
          rw [show J i = a i • L.localValue i from rfl, value_smul, smul_eq_mul, mul_comm]
          rfl
  · intro i hi
    by_contra hn
    exact hi (ha (show i ∈ L.active a from (mul_ne_zero_iff.mp hn)))

end TransferIntegral

attribute [local instance] SphericalModel.affine SphericalModel.finiteType

theorem adelicComparison : AdelicComparisonStatement.{v,w,v',w',u,m,n} := by
  intro F _ _ G _ _ D V W _ _ t P s C _ h l j hj p hp
  obtain ⟨H, _, hs, ho⟩ := h l ⟨j, hj⟩ p hp
  rw [AdelicProperLevi.Values.endoscopic, dite_eq_left hj]
  exact (H.stable_eq _ _ hs).trans ((globalTransfer H.D H.X H.O H.B H.measure H.R
    H.compatible H.blocks H.converges H.lower H.upper H.f).trans (H.ordinary_eq _ _ ho))

end Langlands.Stabilization.Local.WeightedCharacters
