import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Langlands.BaseChange.Norm
import Mathlib.Algebra.Polynomial.Eval.Irreducible

/-! # Ellipticity of regular powers -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands

variable {F : Type*} [Field F] {r n : ℕ}
local notation "G" => GeneralLinear r F

private theorem evaluation_range_le {x y : G} (hx : IsRegularSemisimple x)
    (hy : IsRegularSemisimple y) (hc : Commute x y) :
    (charpolyRootEvaluation x.val).range ≤ (charpolyRootEvaluation y.val).range := by
  have h₁ := (regularMatrixCentralizerAlgebra F r x.val hx).2.2.2
  have h₂ := (regularMatrixCentralizerAlgebra F r y.val hy).2.2.2
  obtain ⟨b, hb⟩ := (h₁ y.val).mpr (show Commute y.val x.val from congrArg Units.val hc.symm.eq)
  rintro _ ⟨a, rfl⟩
  apply (h₂ _).mpr
  rw [← hb]
  exact (Commute.all a b).map (charpolyRootEvaluation x.val)

/-- The characteristic polynomial algebras of two commuting regular semisimple
matrices identify through their common matrix centralizer. -/
def kpTraceRegularAlgebraEquiv {x y : G} (hx : IsRegularSemisimple x)
    (hy : IsRegularSemisimple y) (hc : Commute x y) :
    AdjoinRoot x.val.charpoly ≃ₐ[F] AdjoinRoot y.val.charpoly :=
  (AlgEquiv.ofInjective _ (regularMatrixCentralizerAlgebra F r x.val hx).2.2.1).trans
    ((Subalgebra.equivOfEq _ _ (le_antisymm (evaluation_range_le hx hy hc)
      (evaluation_range_le hy hx hc.symm))).trans
        (AlgEquiv.ofInjective _ (regularMatrixCentralizerAlgebra F r y.val hy).2.2.1).symm)

theorem kpTrace_elliptic_of_commute {x y : G} (hx : IsRegularElliptic x)
    (hy : IsRegularSemisimple y) (hc : Commute x y) : IsRegularElliptic y := by
  refine ⟨hy, ?_⟩
  rw [← AdjoinRoot.isField_iff_irreducible]
  exact (kpTraceRegularAlgebraEquiv hx.1 hy hc).toMulEquiv.symm.isField
    (AdjoinRoot.isField_iff_irreducible.mpr hx.2)

theorem kpTrace_elliptic_power {x : G} (hx : IsRegularElliptic x)
    (hy : IsRegularSemisimple (x ^ n)) : IsRegularElliptic (x ^ n) :=
  kpTrace_elliptic_of_commute hx hy ((Commute.refl x).pow_right n)

/-- At any place where the root stays elliptic, failure of rational ellipticity
of the power forces the local power to be singular. -/
theorem kpTrace_singular_power_at_elliptic [CharZero F] {E : Type*} [Field E] [Algebra F E]
    {x : G} (hx : IsRegularElliptic (baseChange F E r x)) (h : ¬ IsRegularElliptic (x ^ n)) :
    ¬ IsRegularSemisimple (baseChange F E r x ^ n) := by
  intro hp
  have he := (kpTrace_elliptic_power hx hp).2
  rw [← map_pow] at he
  change Irreducible ((x ^ n).val.map (algebraMap F E)).charpoly at he
  rw [Matrix.charpoly_map] at he
  have hir := (Matrix.charpoly_monic (x ^ n).val).irreducible_of_irreducible_map _ _ he
  exact h ⟨hir.separable, hir⟩

end Langlands.KazhdanPatterson
