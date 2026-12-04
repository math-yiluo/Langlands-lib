import Langlands.Correspondence.UnramifiedNormalization
import Langlands.Representation.Twist.Definitions

/-! # Character twists of subquotients -/

namespace Langlands.Automorphic.StableTwist

open Langlands.Correspondence

universe uU uW

variable {G : Type*} [Group G] {U : Type uU} {W : Type uW}
  [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

/-- A common character twist preserves the subquotient relation. -/
theorem isSubquotientOf_twist {ρ : Representation ℂ G U} {π : Representation ℂ G W}
    (χ : G →* ℂˣ) (h : IsSubquotientOf ρ π) :
    IsSubquotientOf (Langlands.twist χ ρ) (Langlands.twist χ π) := by
  obtain ⟨S, f, hf⟩ := h
  let S' : Subrepresentation (Langlands.twist χ ρ) :=
    ⟨S.toSubmodule, fun g v hv => by
      change ((χ g : ℂˣ) : ℂ) • ρ g v ∈ S.toSubmodule
      exact S.toSubmodule.smul_mem _ (S.apply_mem_toSubmodule g hv)⟩
  refine ⟨S', ⟨f.toLinearMap, fun g => LinearMap.ext fun y => ?_⟩, hf⟩
  have h1 : S'.toRepresentation g y = ((χ g : ℂˣ) : ℂ) • S.toRepresentation g y := rfl
  change f.toLinearMap (S'.toRepresentation g y) = ((χ g : ℂˣ) : ℂ) • π g (f.toLinearMap y)
  rw [h1, map_smul]
  congr 1
  exact Representation.IntertwiningMap.isIntertwining _ _ f g y

end Langlands.Automorphic.StableTwist
