import Langlands.Stabilization.Geometric.Descent.SL2Pair.Specialization
import Langlands.Stabilization.Geometric.Descent.SL2Pair.ModelInduction

/-! # Specialization at a quarter turn paired with a shear: proof -/

noncomputable section

universe v w r v' w' r'

open CategoryTheory Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

set_option backward.isDefEq.respectTransparency false

/-- The geometry, labels and both rational sums at the quarter turn paired
with a shear, with the conditional specializations of the coefficient
identities. -/
theorem specialization : SpecializationStatement.{v, w, r, v', w', r'} := by
  intro hc h hr hj hd hl S hS T U D E C A ha R m hn
  dsimp only
  have hell := orbital_mem_Γell h hr S hj hS D hc
  refine ⟨gamma_not_semisimple ℚ hj, (hj ℚ).2.2.2.2.1, component_elliptic_c hj hc,
    modelShear_ne_one ℚ hj, fun n => modelShear_unipotent ℚ hj (Fin n), hc.2.2.2.1,
    splitLevels_outside ℚ S, descendant_hyperspecial (component ℚ).reductive S hj hd hl hS,
    modelDescendant_jordan hc h hr S, D.invariant_ne_zero _, E.invariant_ne_zero _,
    (gammaIndex_admissible_iff h hr S hj _ D hd).mpr hS, hell, C.extended_of_elliptic hell,
    gammaIndex_notMem_Γunip h hr S hj _ D, modelIndex_admissible hc h hr S hj hS E,
    modelIndex_mem_ΓellUnip hc h hr S hj hS E, modelIndex_mem_ΓEunip hc h hr S E A hj hS,
    modelStrictlySmaller hc h hr, fun a => matchesQuarterTurn_iff ha R m hn a, ?_⟩
  intro a hm b bE hb hbE
  have h₁ := quarterTurnFibre_apply ha R m hn a hm A.aEll b hb
  have h₂ := quarterTurnFibre_apply ha R m hn a hm A.aEndEll bE hbE
  refine ⟨h₁, h₂, fun he => he.trans h₁, fun he => he.trans h₂, ?_⟩
  intro X hX ih
  have hk := modelIndex_comparison hc h hr S E A hj hS hX ih
  have hs := h₂.trans (hk.trans h₁.symm)
  exact ⟨hs, fun he heE => heE.trans (hs.trans he.symm)⟩

end Langlands.Stabilization.Geometric.Descent.SL2Pair
