import Langlands.Shimura.Unitary.HarrisClozelGlobalJLStatement
import Langlands.Representation.Unitary.DiscretePart
import Mathlib.RepresentationTheory.Irreducible

/-! # Closed irreducible summands and their finite local occurrences -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.HarrisClozel

variable {G H V W : Type} [Group G] [Group H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V}

/-- Regard a closed irreducible invariant subspace as a bundled subrepresentation. -/
def subrepresentationOfIrreducible {P : Submodule ℂ V}
    (hP : Langlands.Analysis.IsIrreducibleSubrepresentation ρ P) :
    Subrepresentation ρ :=
  ⟨P, fun g _ hx => hP.2.2.1 g _ hx⟩

/-- The bundled subrepresentation has the irreducibility property in the global
Jacquet–Langlands statement. -/
theorem isClosedIrreducible_subrepresentationOfIrreducible {P : Submodule ℂ V}
    (hP : Langlands.Analysis.IsIrreducibleSubrepresentation ρ P) :
    IsClosedIrreducible (subrepresentationOfIrreducible hP) :=
  ⟨hP.2.1, hP.1, fun T hT hc => hP.2.2.2 T.toSubmodule hT hc
    fun g _ hx => T.apply_mem_toSubmodule g hx⟩

/-- An irreducible local factor occurring through a nonzero map into the ambient space
embeds equivariantly into the summand containing its image. -/
theorem exists_localIntertwiningMap_of_range_le
    (T : Subrepresentation ρ) (incl : H →* G) {σ : Representation ℂ H W}
    (hσ : σ.IsIrreducible) (j : W →ₗ[ℂ] V) (hj : j ≠ 0)
    (hT : LinearMap.range j ≤ T.toSubmodule)
    (he : ∀ g x, j (σ g x) = ρ (incl g) (j x)) :
    ∃ f : σ.IntertwiningMap (T.toRepresentation.comp incl), Function.Injective f := by
  let j₀ : σ.IntertwiningMap (ρ.comp incl) := ⟨j, fun g => LinearMap.ext (he g)⟩
  let := hσ
  have hzero : j₀ ≠ 0 := fun h => hj (congrArg Representation.IntertwiningMap.toLinearMap h)
  have hinj : Function.Injective j₀ :=
    (Representation.IsIrreducible.injective_or_eq_zero j₀).resolve_right hzero
  let f : σ.IntertwiningMap (T.toRepresentation.comp incl) :=
    ⟨j.codRestrict T.toSubmodule (fun x => hT ⟨x, rfl⟩),
      fun g => LinearMap.ext fun x => Subtype.ext (he g x)⟩
  exact ⟨f, fun _ _ h => hinj (congrArg Subtype.val h)⟩

end Langlands.Shimura.HarrisClozel
