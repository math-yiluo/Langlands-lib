import Langlands.Endoscopy.Tempered.FullOrbitSumStatement
import Langlands.Endoscopy.Tempered.RationalOrbitalProof
import Langlands.Endoscopy.Tempered.ComponentOrbital

/-! # Weighted full orbital sums from connected product classes: proof -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

open MeasureTheory MeasureTheory.Measure TraceFormula QuotientIntegration HarmonicAnalysis Topology
open scoped Classical

universe b m a d g k r j

attribute [local instance high] quotientMeasurable
attribute [local instance] quotientBorel

/-- A twisted orbital integral whose orbit map is a closed embedding is the value
of a distribution: the integrand is integrable for every Schwartz–Bruhat test. -/
private theorem orbitLinear {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} {θ : G →* G} (hθ : Continuous θ)
    {δ : G} (Q : LeviOrbitMeasure ν θ δ) (ho : IsClosedEmbedding (twistedOrbitFunction θ δ id)) :
    ∃ A : Distribution G, ∀ f, A f = twistedOrbitalIntegral θ δ Q.quotient f := by
  let ψ := twistedOrbitFunction θ δ id
  let D := twistedCentralizer θ δ
  have hD : IsClosed (D : Set G) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul hθ) continuous_const
  have hi (f : SchwartzBruhat G) : Integrable (⇑f ∘ ψ) Q.quotient := by
    obtain ⟨F,hF,hFc,hφ⟩ := ComponentOrbital.exists_quotient_lift D hD Q.center (⇑f ∘ ψ)
      (f.continuous.comp ho.continuous) (f.hasCompactSupport.comp_isClosedEmbedding ho)
    rw [← hφ]
    exact Q.compatible.averaging_integrable _ hF hFc
  refine ⟨{ toFun := fun f => ∫ q, f (ψ q) ∂Q.quotient
            map_add' := fun f h => integral_add (hi f) (hi h)
            map_smul' := fun c f => integral_const_mul c _ }, ?_⟩
  intro f
  unfold twistedOrbitalIntegral
  apply integral_congr_ae
  filter_upwards with q
  induction q using Quotient.inductionOn with
  | h x => rfl

/-- `FullOrbitSumStatement`: the weighted full orbital sum is a distribution whose
value depends only on the restriction of the test to the embedded product, and
`n` times it is the weighted sum of the connected product orbital sums. -/
theorem fullOrbitSum : FullOrbitSumStatement.{b,m,a,d,g,k,r,j} := by
  intro ι _ _ H _ _ _ _ _ _ _ _ Γ μ σ O G _ _ _ _ _ _ _ ν _ θ D e K _ γ w n hn C
  choose A hA using fun r : D.R => orbitLinear C.full (D.atPoint r)
    (C.fiber (r,⟨0,hn⟩)).orbit
  let T : Distribution G := ∑ r, D.weight r • A r
  have hT (f : SchwartzBruhat G) : T f = D.value f := by
    simp only [T, FullOrbitForm.value, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, hA]
  let row := fun (f : SchwartzBruhat G) (x : O.Rows γ) =>
    w x.1 * (∏ i, O.weight i (γ x.1 i) (x.2 i)) *
      twistedOrbitalIntegral (piTwist σ) (fun i => O.point i (γ x.1 i) (x.2 i))
        (O.atTuple (γ x.1) x.2).quotient (⇑f ∘ e)
  have htotal (f : SchwartzBruhat G) : (n : ℂ) * T f = ∑ x, row f x := by
    have hy (y : D.R × Fin n) :
        (∑ x : {x // C.tag x = y}, row f x.val) = D.weight y.1 *
          twistedOrbitalIntegral θ (D.point y.1) (D.atPoint y.1).quotient f := by
      rw [rationalOrbital e (Measure.pi μ) ν C.closed C.haar (piTwist σ) θ
        C.small C.full C.twist _ _ _ _ (C.fiber y) f, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h := C.weights x.val
      rw [x.property] at h
      exact congrArg (fun z : ℂ => z * _) h.symm
    rw [← Fintype.sum_fiberwise C.tag (row f), Finset.sum_congr rfl (fun y _ => hy y),
      Fintype.sum_prod_type, hT, FullOrbitForm.value, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    change _ = ∑ _ : Fin n, D.weight r *
      twistedOrbitalIntegral θ (D.point r) (D.atPoint r).quotient f
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨T,hT,?_,?_⟩
  · intro f h he
    apply mul_left_cancel₀ (show (n : ℂ) ≠ 0 by exact_mod_cast hn.ne')
    rw [htotal, htotal]
    have hh : ⇑f ∘ e = ⇑h ∘ e := funext he
    simp only [row, hh]
  · intro f h he
    have hh : ⇑f ∘ e = ⇑h := funext he
    rw [htotal, Fintype.sum_sigma]
    simp only [row, hh, orbitAverage, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.proj_apply, LeviOrbitFamily.productSum, Finset.mul_sum, mul_assoc]

end Langlands.Endoscopy.Tempered
