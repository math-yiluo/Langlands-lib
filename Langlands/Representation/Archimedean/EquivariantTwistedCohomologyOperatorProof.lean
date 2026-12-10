import Langlands.Representation.Archimedean.EquivariantTwistedCohomologyOperatorStatement
import Langlands.Representation.Archimedean.RelativeCohomologyMaps
import Langlands.Representation.Archimedean.RelativeCohomologyPullback

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uV

open HarishChandraPair

/-- The pullback on Lie algebra arguments followed by the coefficient map induces
exactly the operator specified on cocycle representatives. -/
theorem equivariantTwistedCohomologyOperator :
    EquivariantTwistedCohomologyOperatorStatement.{uK, uL, uV} := by
  intro K _ L _ _ V _ _ P ρ π θK D A h𝔨 had hK hL q
  let f : CohomologyPullback P P (ρ.comp θK) (π.comp D) ρ π :=
    ⟨θK, D, h𝔨, had, fun _ => rfl, fun _ => rfl⟩
  let a : coefficientIntertwiners (ρ.comp θK) (π.comp D) ρ π :=
    ⟨A, mem_coefficientIntertwiners.mpr ⟨hK, hL⟩⟩
  let T := (P.cohomologyMap a q).comp (f.cohomologyMap q)
  have hmap (c : P.cocycles ρ π q) : ∃ c' : P.cocycles ρ π q,
      c'.val = A.compAlternatingMap (c.val.compLinearMap D.toLinearMap) ∧
      T (Submodule.Quotient.mk c) = Submodule.Quotient.mk c' := by
    change ∃ c', _ ∧ P.cohomologyMap a q (f.cohomologyMap q (Submodule.Quotient.mk c)) =
      Submodule.Quotient.mk c'
    rw [CohomologyPullback.cohomologyMap, Submodule.mapQ_apply,
      HarishChandraPair.cohomologyMap, Submodule.mapQ_apply]
    exact ⟨_, rfl, rfl⟩
  refine ⟨T, ?_, ?_⟩
  · intro c c' h
    obtain ⟨c'', hc'', he⟩ := hmap c
    have hc : c'' = c' := Subtype.ext (hc''.trans h.symm)
    simpa only [hc] using he
  · intro T' hT'
    apply LinearMap.ext
    intro x
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨c', hc', he⟩ := hmap c
    exact (hT' c c' hc').trans he.symm

end Langlands.Archimedean
