import Langlands.Endoscopy.ArthurExtensionStatement

/-! # Descent of the normalized twist to the Arthur quotient -/

namespace Langlands.Endoscopy

/-- Multiplicity one makes the descent compatible with every intertwiner. -/
theorem arthurQuotient : ArthurQuotientStatement := by
  intro G _ k _ V _ _ W _ _ θ I π N χ Ω T hT q hq hmult S hS
  -- Untwist the composite qT to apply multiplicity one.
  let f := S.symm.toLinearMap.comp (q.toLinearMap.comp T.op.toLinearMap)
  have hf : ∀ g x, f (I g x) = π g (f x) := by
    intro g x
    change S.symm (q (T.op (I g x))) = π g (S.symm (q (T.op x)))
    apply S.injective
    rw [S.apply_symm_apply, hS, S.apply_symm_apply, T.intertwine, q.isIntertwining]
  obtain ⟨a, ha⟩ := hmult (f.intertwiningMap_of_isIntertwiningMap I π hf)
  let A := a • S.toLinearMap
  have hA (x : V) : A (q x) = q (T.op x) := by
    change a • S (q x) = q (T.op x)
    specialize ha x
    change S.symm (q (T.op x)) = a • q x at ha
    rw [← map_smul, ← ha, S.apply_symm_apply]
  have hAA : Function.Involutive A := by
    intro y
    obtain ⟨x, rfl⟩ := hq y
    rw [hA, hA, hT]
  refine ⟨LinearEquiv.ofInvolutive A hAA, ⟨hAA, ?_, ?_⟩, ?_⟩
  · intro g y
    change a • S (π g y) = π (θ g) (a • S y)
    rw [hS, map_smul]
  · intro r x
    obtain ⟨b, hb⟩ := hmult r
    change A (r x) = r (T.op x)
    rw [hb, map_smul, hA, hb]
  · intro B hB
    ext y
    obtain ⟨x, rfl⟩ := hq y
    exact (hB.2.2 q x).trans (hA x).symm

end Langlands.Endoscopy
