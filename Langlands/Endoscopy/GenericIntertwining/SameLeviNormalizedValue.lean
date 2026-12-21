import Langlands.Endoscopy.GenericIntertwining.LeviChambers
import Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation

/-! # The normalized same-Levi family at a parameter

The value at a parameter `s₀` of the normalized family `r_s⁻¹ J_s` on a set `S` of
parabolic decompositions, as one same-Levi family for `π_{s₀}`: a family with
`SameLeviFamily.IsNormalizedValue` restricted to `S × S` and extended by zero, or the
zero family when there is none.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]
  {Λ : Type w} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]

open Classical in
/-- The value at `s₀` of the normalized family `r_s⁻¹ J_s` on `S`, extended by zero off
`S × S`: if some `R` satisfies `SameLeviFamily.IsNormalizedValue K S π J r s₀ R`, the
zero extension off `S × S` of a chosen such `R`; otherwise the zero family. -/
def SameLeviFamily.normalizedValue {M : Subgroup G} (K : Subgroup G)
    (S : Set (LeviParabolic M)) (π : Λ → Representation ℂ M V)
    (J : ∀ s, SameLeviFamily M (π s)) (r : Λ → LeviParabolic M → LeviParabolic M → ℂ)
    (s₀ : Λ) : SameLeviFamily M (π s₀) :=
  if h : ∃ R, SameLeviFamily.IsNormalizedValue K S π J r s₀ R then
    SameLeviFamily.extendByZero S h.choose
  else fun _ _ => 0

end Langlands.Endoscopy.GenericIntertwining
