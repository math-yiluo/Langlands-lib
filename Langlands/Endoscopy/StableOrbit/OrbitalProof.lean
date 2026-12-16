import Langlands.Endoscopy.StableOrbit.Orbital
import Langlands.Endoscopy.StableOrbit.ParametrizationProof

namespace Langlands.Endoscopy.StableOrbit
open TwistedConjugacy ActionOrbital MeasureTheory

universe u v w

private theorem classIntegral_eq {Γ : Type u} {G : Type v} {X : Type w}
    [Group Γ] [Group G] [MulDistribMulAction Γ G] [MulAction Γ X] [MulAction G X]
    {x : MulAction.fixedPoints Γ X} {A B : OrbitalFamily G x}
    (hAB : IsTransported G x A B) (f : X → ℂ) (c : RationalClasses G x) :
    classIntegral G x A f c = classIntegral G x B f c := by
  let := A.measurableSpace c
  let := B.measurableSpace c
  obtain ⟨r, hr, e, he, hm⟩ := hAB c
  unfold classIntegral orbitalIntegral
  rw [← hm.integral_comp']
  apply integral_congr_ae
  filter_upwards with q
  induction q using Quotient.inductionOn with
  | _ a =>
    rw [he]
    change f (a⁻¹ • ((A.repr c).val • x.val)) = f ((r * a)⁻¹ • ((B.repr c).val • x.val))
    rw [← hr, mul_inv_rev, mul_smul, inv_smul_smul]

theorem orbitalIndependence : OrbitalIndependenceStatement.{u, v, w} := by
  intro Γ G X _ _ _ _ _ _ _ x _ h A B hAB weight f
  obtain ⟨e, he⟩ := parametrization Γ G X x h
  have hinv (c : RationalClasses G x) :
      invariant G x h (A.repr c) = invariant G x h (B.repr c) := by
    apply Subtype.ext
    exact (he _).symm.trans ((congrArg (fun d => (e d).val.val)
      ((A.class_repr c).trans (B.class_repr c).symm)).trans (he _))
  unfold kappaOrbitalIntegral stableOrbitalIntegral
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.sum_congr rfl
    intro c _
    rw [hinv c, classIntegral_eq hAB f c]
  · exact Finset.sum_congr rfl (fun c _ => classIntegral_eq hAB f c)
  · simp only [one_mul]

end Langlands.Endoscopy.StableOrbit
