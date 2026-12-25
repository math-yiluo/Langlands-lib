import Langlands.Endoscopy.Generic.NormalizedPatch
import Langlands.Endoscopy.Generic.ExponentialVolumesProof
import Langlands.Endoscopy.Tempered.OrbitPatchLiftProof
import Langlands.HarmonicAnalysis.HaarLine.Quotient

/-! # Scaling the quotient integral and lifting the orbit patch -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Generic
open MulAction NormedSpace MeasureTheory MeasureTheory.Measure Filter Tempered HarmonicAnalysis
open QuotientIntegration ActionOrbital Module
universe g u

/-- The constants of `exponentialVolumes` for `μ` and the given stabilizer
measure give one rescaling `r = a / b` of the orbital distribution that keeps
`μ` in `QuotientOrbital` and yields `OrbitPatch` for every matching lattice and
contracting sequence. -/
theorem normalizedPatch : NormalizedPatchStatement.{g,u} := by
  intro F _ _ _ _ _ _ A _ _ _ _ G _ _ _ _ _ μ _ _ Y _ _ _ _ i ρ e x d L R
    hi he h1 hrep hn hact hd hsec hlo hlc hR
  obtain ⟨mQ,bQ,ν,⟨mH,bH,mulH,ds,hds,hds',hc⟩,hint,heval⟩ := hR
  obtain ⟨a,b,ha,hb,hvol⟩ := exponentialVolumes i ρ e x d L μ ds hi he h1 hrep hn hact hd hlo hlc
  let r := a / b
  have hr : 0 < r := div_pos ha hb
  have heval' (f : SchwartzBruhat Y) :
      ((r : ℂ) • R) f = orbitalIntegral G x (r • ν) f := by
    rw [LinearMap.smul_apply, smul_eq_mul, heval, orbitalIntegral, orbitalIntegral,
      integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  refine ⟨r,hr,?_,?_⟩
  · have hc' := hc.smul_smul (a := 1) one_ne_zero (inv_ne_zero hr.ne')
    rw [one_smul, one_div, inv_inv] at hc'
    exact ⟨mQ,bQ,r • ν,⟨mH,bH,mulH,r⁻¹ • ds,IsHaarMeasure.nnreal_smul ds (inv_ne_zero hr.ne'),
      inferInstance,hc'⟩,fun f => (hint f).smul_measure_nnreal,heval'⟩
  intro B t hbo hbc hmatch ht
  refine ⟨mH,bH,mulH,mQ,bQ,a • μ,IsHaarMeasure.nnreal_smul μ ha.ne',
    b • ds,IsHaarMeasure.nnreal_smul ds hb.ne',inferInstance,r • ν,finrank F (LinearMap.ker d),
    hc.smul_smul ha.ne' hb.ne',heval',?_⟩
  let : CompleteSpace Y := FiniteDimensional.complete F Y
  have hlift := orbitPatchLift i ρ e x d L B t hi he h1 hrep hact hd hsec hlo hlc hbo hbc hmatch ht
  filter_upwards [hlift,hvol t ht] with n hpatch hn'
  obtain ⟨K,hK,hko,hkc,hg,hh⟩ := hn'
  rw [← hK] at hpatch
  refine ⟨K,hko,hkc,hpatch,?_,hh⟩
  rw [Nat.add_comm, LinearMap.finrank_range_add_finrank_ker]
  exact hg

end Langlands.Endoscopy.Generic
