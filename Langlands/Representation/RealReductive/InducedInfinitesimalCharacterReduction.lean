import Langlands.Representation.RealReductive.HarishChandraParameterOrbits
import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterReductionStatement
import Langlands.Representation.RealReductive.ParabolicCartanSum
import Langlands.Representation.RealReductive.ParabolicInductionParameterReduction

/-! # Proof of the reduction for normalized induction -/

set_option autoImplicit false

universe u v w

namespace Langlands.RealReductive

open Langlands.Algebra Langlands.Algebra.HarishChandra

/-- On the Cartan sum, combine the parameter formula and the Weyl orbit
criterion with injectivity of restriction to the split part in the exponent. -/
theorem inducedInfinitesimalCharacterReduction :
    InducedInfinitesimalCharacterReductionStatement.{u, v, w} := by
  intro hz hs splitCartan finiteW harishChandraIso hEval 𝔸 _ _ _ _ _ G _ _ _ R P hR T hT
  obtain ⟨H, e, hH, he⟩ := P.exists_cartan_sum hz T hT
  have hTC := P.zeroLevi.isSplitCartan_complexified splitCartan T hT.1
  have hHC := R.isSplitCartan_complexified splitCartan H hH
  have := R.hasCentralRadical_complexLieAlgebra
  have hFinite : Finite (absoluteWeylGroup (complexifiedLieSubalgebra H)) :=
    finiteW ℂ R.complexLieAlgebra _ hHC.isLieAbelian hHC.iSup_weightSpace_eq_top
  obtain ⟨hUnique, hOrbit⟩ := harishChandraParameter_orbits harishChandraIso hEval hHC
  refine ⟨H, e, hH, he, hTC, hHC, hFinite, hUnique, hOrbit, ?_⟩
  intro σ Λσ χσ hχσ hσ
  exact ⟨parabolicInductionParameterReduction hz hs 𝔸 G R P hR T H e he hHC σ Λσ χσ hχσ hσ,
    fun Λ => P.inductionExponent_fibre e Λσ Λ⟩

end Langlands.RealReductive
