import Langlands.Stabilization.Local.CompactPhiEquivariance
import Langlands.Stabilization.Local.CompactCharacterProof

/-! # Moving the lattice index under central translation -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.CompactSpectrum
open HarmonicAnalysis Chamber Spectral

universe u v w t r s

private theorem monomial_sum {E : Type r} [AddCommGroup E] [Module ℝ E]
    {Λ : AddSubgroup E} (x y : Λ) (a : Torus Λ) :
    monomial (x + y) a = monomial x a * monomial y a := by
  obtain ⟨_, l, rfl⟩ := a
  change Complex.exp (l (↑(x + y) : E)) = Complex.exp (l x) * Complex.exp (l y)
  rw [AddSubgroup.coe_add, map_add, Complex.exp_add]

private theorem central_value {V : Type t} [AddCommGroup V] [Module ℂ V]
    (D : InducingFamily.{r,t} V) (H : D.Λ) (c : ℂ) (f g : V)
    (hw : ∀ P x, D.ω P (x + H.val) = D.ω P x)
    (h : ∀ a, denominator D.poles a ≠ 0 → D.J g (a, 1) = c * D.J f (a, 1) / monomial H a)
    (μ : D.Parameter) :
    D.compactJ g μ = c / phase H μ * D.compactJ f μ := by
  unfold InducingFamily.compactJ chamberSum
  rw [mul_finsum]
  refine finsum_eq_of_bijective (fun x => x + H) (Equiv.addRight H).bijective fun x => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  have he (t : D.Parameter) :
      coefficient (Spectral.twist μ (D.J g)) x (contour (D.ν P) t) =
        c / phase H μ * coefficient (Spectral.twist μ (D.J f)) (x + H) (contour (D.ν P) t) := by
    have hn : denominator D.poles (translate μ (contour (D.ν P) t)) ≠ 0 := by
      rw [translate_contour]
      exact (D.deep P).nonzero _
    simp only [coefficient, stripped, Spectral.twist, h _ hn, monomial_translate, monomial_sum,
      div_eq_mul_inv, mul_inv_rev]
    ring
  simp only [summand, AddSubgroup.coe_add, hw, he, integral_const_mul]
  ring

theorem compactPhiEquivariance : CompactPhiEquivarianceStatement.{u,v,w,t,r,s} := by
  intro M _ _ _ B _ D ι O G _ _ _ I S hs T hT
  constructor
  · intro z zM hz f φ hφ
    apply hs
    intro i μ
    obtain ⟨H,c,hw,hJ,htr⟩ := hz i
    rw [htr, hφ, hT, hT]
    exact central_value (S.family i) H c f _ hw (hJ f) μ
  · intro χ χM hχ f φ hφ
    apply hs
    intro i μ
    obtain ⟨j,ν,c,htr,hJ⟩ := hχ i μ
    rw [htr, hφ, hT, hT]
    have e := hJ.equal f
    change (S.family i).compactJ (Distribution.multiplyTest χ f) μ =
      (S.family j).compactJ (c • f) ν at e
    obtain ⟨A,hA⟩ := (InducingFamily.compactCharacter (S.family j)).1
    rw [e, ← hA, ← hA, map_smul, Pi.smul_apply, smul_eq_mul]

end Langlands.Stabilization.Local.CompactSpectrum
