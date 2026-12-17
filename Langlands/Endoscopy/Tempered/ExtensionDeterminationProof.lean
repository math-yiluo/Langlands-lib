import Langlands.Endoscopy.Tempered.ExtensionDeterminationStatement

/-! # Recovery of paired extensions from weighted twisted traces -/

namespace Langlands.Endoscopy.Tempered

open BaseChange

universe m v j

/-- The weighted twisted character on a spanning set determines the extension
at every index of nonzero weight. -/
theorem extensionDetermination : ExtensionDeterminationStatement.{m, v, j} := by
  intro M _ _ _ _ _ _ _ _ μ _ θ hθ horder
  obtain ⟨n, hn, hiter⟩ := horder
  intro J _ V _ _ π ha hirr hne c A B S hspan htest
  have heq : extensionCharacter μ π ha c A = extensionCharacter μ π ha c B :=
    LinearMap.ext_on hspan fun f hf => htest f hf
  have hscalar (a : J) : ∃ z : ℂ, (B a).toLinearMap = z • (A a).toLinearMap := by
    obtain ⟨z, hz, _⟩ := admissibleSchur_scalarEndomorphism (π a) (ha a) (hirr a)
      ((A a).symm.toIntertwiningMap.comp (B a).toIntertwiningMap)
    refine ⟨z, LinearMap.ext fun x => ?_⟩
    have h := congrArg (fun T : (π a).IntertwiningMap (π a) => T x) hz
    change (A a).symm (B a x) = z • x at h
    change B a x = z • A a x
    exact ((A a).apply_symm_apply _).symm.trans
      ((congrArg (A a) h).trans (map_smul (A a).toLinearEquiv z x))
  choose z hz using hscalar
  have hind := twistedDistribution_linearIndependent_of_iterate μ θ hθ n hn hiter π ha hirr hne
    (fun a => (A a).toLinearMap) (fun a g => (A a).isIntertwining' g) (fun a => (A a).injective)
  unfold extensionCharacter at heq
  simp_rw [hz, twistedDistribution_smul, smul_smul] at heq
  have hcoeff := Fintype.linearIndependent_iffₛ.mp hind c (fun a => c a * z a) heq
  intro a hca
  have hone : z a = 1 := mul_left_cancel₀ hca ((hcoeff a).symm.trans (mul_one _).symm)
  have hmap := hz a
  rw [hone, one_smul] at hmap
  exact Representation.Equiv.ext (funext fun x => LinearMap.congr_fun hmap.symm x)

end Langlands.Endoscopy.Tempered
