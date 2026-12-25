import Langlands.Endoscopy.Tempered.ExponentialOrbitStatement
import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialChart
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # The inverse function theorem on an exponential conjugacy orbit -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter NormedSpace HarmonicAnalysis.UnitConjugation

/-- Lift a basis through the commutator, then apply the inverse function theorem
in the finite dimensional target of the local conjugation map. -/
theorem exponentialOrbit : ExponentialOrbitStatement := by
  classical
  intro F _ _ _ _ A _ _ _ P V _ _ _ _ _ i j x s hj hl hs
  let b := Module.finBasis F V
  choose y hy using fun k => hl (b k)
  let t : V →L[F] P := (b.constr F y).toContinuousLinearMap
  let u := i ∘L t
  let c (v : V) := exp (-u v) * j x * exp (u v)
  have hd : HasStrictFDerivAt c (j ∘L ContinuousLinearMap.id F V) 0 := by
    have h (w : V →L[F] A) : HasStrictFDerivAt (fun v => exp (w v)) w 0 := by
      have he : HasStrictFDerivAt exp (1 : A →L[F] A) (w 0) := by
        rw [map_zero]
        exact hasStrictFDerivAt_exp_zero_of_radius_pos (exponentialPositiveRadius F A)
      exact he.comp 0 w.hasStrictFDerivAt
    refine (((h (-u)).mul' (hasStrictFDerivAt_const (𝕜 := F) (j x) (0 : V))).mul'
      (h u)).congr_fderiv ?_
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro k
    have ht : t (b k) = y k := b.constr_basis F y k
    simp [u, ht, ← hy k, sub_eq_add_neg]
  let f (v : V) := Function.invFun j (c v)
  have he : ∀ᶠ v in 𝓝 0, f v ∈ s ∧ j (f v) = c v := by
    have ht : Tendsto t (𝓝 0) (𝓝 0) := map_zero t ▸ t.continuous.continuousAt (x := 0)
    filter_upwards [ht.eventually hs] with v hv
    obtain ⟨z, hz, h⟩ := hv
    have heq : j z = c v := h
    change Function.invFun j (c v) ∈ s ∧ j (Function.invFun j (c v)) = c v
    rw [← heq, Function.leftInverse_invFun hj.injective z]
    exact ⟨hz, rfl⟩
  have hcomp : j ∘ f =ᶠ[𝓝 0] c := he.mono fun _ hv => hv.2
  have hf : ContinuousAt f 0 := hj.isInducing.continuousAt_iff.mpr
    (hd.continuousAt.congr hcomp.symm)
  have h0 : f 0 = x := hj.injective <| (he.self_of_nhds.2).trans (by simp [c])
  have df : HasStrictFDerivAt f (ContinuousLinearMap.id F V) 0 :=
    HasStrictFDerivAt.of_comp_of_isEmbedding hf j.hasStrictFDerivAt hj hd hcomp
  let := FiniteDimensional.complete F V
  rw [← h0, ← df.map_nhds_eq_of_surj (by simp)]
  exact he.mono fun _ hv => hv.1

end Langlands.Endoscopy.Tempered
