import Langlands.Endoscopy.Generic.ExponentialBounds
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Tangency and norm comparison for the realized chart -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter NormedSpace Asymptotics HarmonicAnalysis.UnitConjugation
open scoped _root_.Topology
universe f g v y

theorem exponentialBounds : ExponentialBoundsStatement.{f,g,v,y} := by
  intro F _ _ _ A _ _ _ G _ _ _ E _ _ i ρ e hi hρ he hexp
  have he0 : e 0 = 1 := hρ (by rw [hexp _ he, map_zero, exp_zero, map_one])
  let f := fun x => ρ (e x)
  have hf : HasStrictFDerivAt f i 0 := by
    have h : HasStrictFDerivAt exp (1 : A →L[F] A) (i 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero_of_radius_pos (exponentialPositiveRadius F A)
    refine (h.comp 0 i.hasStrictFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds he] with x hx using (hexp x hx).symm
  have hf0 : f 0 = 1 := by simp [f, he0]
  refine ⟨⟨he, he0, ?_⟩, ?_, ?_⟩
  · let p := fun z : E × E => e z.1 * e z.2
    let s := ContinuousLinearMap.fst F E E + ContinuousLinearMap.snd F E E
    let g := fun z => e.symm (p z)
    have hp : ContinuousAt p 0 :=
      ((e.continuousAt he).comp (f := Prod.fst) continuousAt_fst).mul
        ((e.continuousAt he).comp (f := Prod.snd) continuousAt_snd)
    have hp0 : p 0 = e 0 := by simp [p, he0]
    have ht : p 0 ∈ e.target := hp0.symm ▸ e.map_source he
    have hg0 : g 0 = 0 := by rw [show g 0 = e.symm (p 0) from rfl, hp0, e.left_inv he]
    have hd : HasStrictFDerivAt (fun z : E × E => f z.1 * f z.2) (i ∘L s) 0 := by
      refine ((hf.comp (0 : E × E) hasStrictFDerivAt_fst).mul'
        (hf.comp (0 : E × E) hasStrictFDerivAt_snd)).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro z
      simp [s, hf0, add_comm]
    have hg : HasStrictFDerivAt g s 0 := by
      refine HasStrictFDerivAt.of_comp_of_isEmbedding (f := f)
        ((e.continuousAt_symm ht).comp (f := p) hp) (by rw [hg0]; exact hf) hi hd ?_
      filter_upwards [hp (e.open_target.mem_nhds ht)] with z hz
      change ρ (e (e.symm (p z))) = ρ (e z.1) * ρ (e z.2)
      rw [e.right_inv hz, show p z = e z.1 * e z.2 from rfl, map_mul]
    have hdiff := hg.sub s.hasStrictFDerivAt
    rw [sub_self] at hdiff
    exact hdiff
  · obtain ⟨C, hC⟩ := i.antilipschitz_of_isEmbedding hi
    have h : (fun x : E => x - 0) =O[𝓝 0] fun x => i (x - 0) := by
      exact isBigO_iff.mpr ⟨C, Eventually.of_forall fun x => by simpa using hC.le_mul_dist x 0⟩
    have heq : (fun x => f x - f 0) ~[𝓝 0] fun x => i (x - 0) :=
      hf.hasFDerivAt.isLittleO.trans_isBigO h
    simpa only [hf0, sub_zero] using h.trans heq.isBigO_symm
  · simpa only [hf0, sub_zero] using hf.hasFDerivAt.isBigO_sub

end Langlands.Endoscopy.Generic
