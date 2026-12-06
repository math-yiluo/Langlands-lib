import Langlands.BaseChange.SubfieldCommutantParahoric

/-! # The integral lattice in the commutant coordinates -/

noncomputable section

namespace Langlands.BaseChange

open ValuativeRel Langlands.BushnellKutzko Langlands.BushnellKutzko.SplitTypeJacquet
open SubfieldCommutantGroup SubfieldCommutantParahoric

universe u v

/-- The coordinates of the commutant of `Eˣ` come from an `E`-basis in which
the zeroth lattice of the normalized chain is the standard integral lattice. -/
def SubfieldCommutantIntegralCoordinatesStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (E : Type v)
    [Field E] [Algebra F E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [IsDiscreteValuationRing (subfieldIntegers F E)]
    (φ : subfieldIntegers F E ≃+* 𝒪[E])
    (hφ : ∀ a, algebraMap 𝒪[E] E (φ a) = algebraMap _ E a)
    (n : ℕ) [Module E (Fin n → F)] [IsScalarTower F E (Fin n → F)]
    (L : LatticeChain 𝒪[F] F (Fin n → F))
    (hE : ∀ a : Eˣ, subfieldUnits F E (Fin n → F) a ∈ L.stabilizer),
    ∃ B : Module.Basis (Fin (Module.finrank E (Fin n → F))) E (Fin n → F),
      (∀ x, x ∈ L.lattice 0 ↔ ∀ i, B.repr x i ∈ 𝒪[E]) ∧
      ∀ g : subfieldCommutant F E n,
        Matrix.toLin B B (commutantCoordinates φ hφ L hE g : Matrix _ _ E) =
          subfieldLinearMap g

/-- Proof of `SubfieldCommutantIntegralCoordinatesStatement`. -/
theorem subfieldCommutantIntegralCoordinates : SubfieldCommutantIntegralCoordinatesStatement.{u, v} := by
  intro F _ _ _ _ E _ _ _ _ _ _ φ hφ n _ _ L hE
  let C := centralizerChain φ hφ L hE
  let b := commutantBases φ hφ L hE
  let hπ := unif_irreducible (F := E)
  let e := commutantEquiv φ hφ L hE
  refine ⟨coordBasis C b hπ e, ?_, toLin_commutantCoordinates φ hφ L hE⟩
  intro x
  rw [← mem_centralizerChain_lattice φ hφ L hE 0 x]
  have hr := mem_lattice_iff_repr C b hπ (j := 0) (Nat.zero_le C.period) x
  simp only [Nat.cast_zero, Nat.not_lt_zero, false_implies, and_true] at hr
  rw [hr]
  simp only [Valuation.mem_integer_iff, coordBasis, Module.Basis.repr_reindex_apply,
    Equiv.symm_symm]
  exact ⟨fun hx i => hx (e i), fun hx i => by simpa only [e.apply_symm_apply] using hx (e.symm i)⟩

end Langlands.BaseChange
