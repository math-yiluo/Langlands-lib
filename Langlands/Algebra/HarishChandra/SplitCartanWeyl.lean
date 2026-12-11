import Langlands.Algebra.HarishChandra.RootReflectionGroupFiniteProof
import Langlands.Algebra.HarishChandra.SplitCartanReductive
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Root reflections of a complex split Cartan -/

namespace Langlands.Algebra.HarishChandra

open LieAlgebra LieModule

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

/-- The root reflection is induced by a Lie algebra automorphism. -/
theorem IsSplitCartan.exists_reflection_lieEquiv [FiniteDimensional ℂ L] (hC : IsSplitCartan H)
    {α : H →ₗ[ℂ] ℂ} {h : H} {e f : L} (he : e ∈ weightSpace L ⇑α)
    (hf : f ∈ weightSpace L (-⇑α)) (hef : ⁅e, f⁆ = (h : L)) (hα : α h = 2) :
    ∃ E : L ≃ₗ⁅ℂ⁆ L, (∀ y : H, E (y : L) = (y : L) - α y • (h : L)) ∧
      ∃ (heN : IsNilpotent (ad ℂ L e)) (hfN : IsNilpotent (ad ℂ L (-f))),
        E = ((nilpotentAdjointExp e heN).trans (nilpotentAdjointExp (-f) hfN)).trans
          (nilpotentAdjointExp e heN) := by
  let : IsLieAbelian H := hC.isLieAbelian
  exact Langlands.Algebra.HarishChandra.exists_reflection_lieEquiv he hf hef hα

/-- The normalized root reflections of a complex split Cartan generate a finite group. -/
theorem IsSplitCartan.finite_rootReflectionGroup [FiniteDimensional ℂ L] (hC : IsSplitCartan H) :
    Finite (rootReflectionGroup H) := by
  let : HasCentralRadical ℂ L := hC.hasCentralRadical
  exact rootReflectionGroupFinite ℂ L H hC.isLieAbelian hC.iSup_weightSpace_eq_top

end Langlands.Algebra.HarishChandra
