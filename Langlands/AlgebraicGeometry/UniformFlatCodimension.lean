import Langlands.AlgebraicGeometry.SchemeCodimension
import Langlands.AlgebraicGeometry.FlatCodimensionProof

/-! # Uniform codimension bounds on flat pullbacks -/

open AlgebraicGeometry
open scoped ENat

universe u v

namespace Langlands.AlgebraicGeometry

/-- A single degree threshold suffices for every index through a given bound. -/
theorem uniformFlatCodimension : UniformFlatCodimensionStatement.{u, v} := by
  intro D deg X P p hp S T hsub hbound b
  choose N hN using hbound
  refine ⟨(Finset.range (b + 1)).sup N, ?_⟩
  intro d hd
  have : Flat (p d) := hp d
  have good : ∀ i ≤ b, (i : ℕ∞) ≤ schemeCodim (T d i) := by
    intro i hi
    have hle : N i ≤ (Finset.range (b + 1)).sup N :=
      Finset.le_sup (Finset.mem_range_succ_iff.mpr hi)
    exact (hN i d (lt_of_le_of_lt (Int.ofNat_le.mpr hle) hd)).trans
      ((flatCodimension (P d) (X d) (p d)).2 (S d i) (T d i) (hsub d i))
  exact ⟨good, fun i hbad => lt_of_not_ge fun hi => hbad.not_ge (good i hi)⟩

end Langlands.AlgebraicGeometry
