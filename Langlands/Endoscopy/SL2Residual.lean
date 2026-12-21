import Langlands.Endoscopy.SL2NormalizedDerivative
import Langlands.Endoscopy.SL2BruhatJacquetProof
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.RingTheory.SimpleModule.Rank

/-! # The rank-zero residual representation of the split principal series -/

noncomputable section

open Langlands.HarmonicAnalysis Langlands.GroupScheme.SplitExistence

namespace Langlands.Endoscopy.SL2

universe u v w

/-- The symplectic group of the zero space. -/
abbrev SpZero (F : Type u) [Field F] := Matrix.symplecticGroup (Fin 0) F

variable {F : Type u} [Field F]

theorem spZero_eq_one (g : SpZero F) : g = 1 := by
  apply Subtype.ext
  ext i
  exact isEmptyElim i

/-- The rank-zero unit. -/
def spZeroUnit (F : Type u) [Field F] : Representation ℂ (SpZero F) ℂ :=
  Representation.trivial ℂ _ _

variable {Y : Type w} [AddCommGroup Y] [Module ℂ Y]

theorem spZero_irreducible_iff (π : Representation ℂ (SpZero F) Y) :
    π.IsIrreducible ↔ Module.finrank ℂ Y = 1 := by
  let e : Subrepresentation π ≃o Submodule ℂ Y :=
    { toFun := Subrepresentation.toSubmodule
      invFun := fun S => ⟨S, by
        intro g v hv
        rw [spZero_eq_one g, map_one, Module.End.one_apply]
        exact hv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  rw [← isSimpleModule_iff_finrank_eq_one, isSimpleModule_iff]
  exact e.isSimpleOrder_iff

theorem spZeroUnit_irreducible (F : Type u) [Field F] : (spZeroUnit F).IsIrreducible :=
  (spZero_irreducible_iff _).mpr (by simp)

theorem spZero_unique (π : Representation ℂ (SpZero F) Y) (h : π.IsIrreducible) :
    Nonempty (π.Equiv (spZeroUnit F)) := by
  have hd := (spZero_irreducible_iff π).mp h
  have := Module.finite_of_finrank_pos (R := ℂ) (M := Y) (by omega)
  let e : Y ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq Y ℂ (by simp [hd])
  refine ⟨Representation.Equiv.mk e fun g => ?_⟩
  rw [spZero_eq_one g, map_one, map_one]
  rfl

/-- The rank-one Levi inclusion, with the residual symplectic factor explicit. -/
def rankOneLevi (F : Type u) [Field F] : Fˣ × SpZero F →* B F where
  toFun m := upper m.1 0
  map_one' := by
    apply Subtype.ext
    change sl2Diag (1 : Fˣ) * sl2Upper (0 : F) = 1
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [sl2Diag, sl2Upper, Fin.sum_univ_two]
  map_mul' m n := by
    apply Subtype.ext
    change sl2Diag (m.1 * n.1) * sl2Upper (0 : F) =
      (sl2Diag m.1 * sl2Upper (0 : F)) * (sl2Diag n.1 * sl2Upper (0 : F))
    have h0 : sl2Upper (0 : F) = 1 := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [sl2Upper]
    simp only [h0, mul_one]
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [sl2Diag, Fin.sum_univ_two, mul_comm]

theorem rankOneLevi_apply (m : Fˣ × SpZero F) : rankOneLevi F m = upper m.1 0 := rfl

theorem rankOneLevi_injective (F : Type u) [Field F] : Function.Injective (rankOneLevi F) := by
  intro m n h
  apply Prod.ext
  · simpa only [rankOneLevi_apply, first_upper] using congrArg (first F) h
  · rw [spZero_eq_one m.2, spZero_eq_one n.2]

variable [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
variable {X : Type v} [AddCommGroup X] [Module ℂ X]

/-- The entire normalized Jacquet module is the exterior product of `χ` and `π`. -/
def IsPureJacquet (ρ : Representation ℂ (G F) X) (χ : Quasicharacter F)
    (π : Representation ℂ (SpZero F) Y) : Prop :=
  ∃ e : Jacquet.Coinvariants ρ (unipotent F) ≃ₗ[ℂ] Y, ∀ (a : Fˣ) (g : SpZero F) x,
    e (normalizedJacquetAction ρ (rankOneLevi F (a, g)) x) = (χ a : ℂ) • π g (e x)

theorem isPureJacquet_iff [Nontrivial Y] [FiniteDimensional ℂ Y]
    (ρ : Representation ℂ (G F) X) (χ : Quasicharacter F) (π : Representation ℂ (SpZero F) Y) :
    IsPureJacquet ρ χ π ↔ normalizedWeight ρ χ = ⊤ ∧
      Module.finrank ℂ (normalizedWeight ρ χ) = Module.finrank ℂ Y := by
  constructor
  · rintro ⟨e, he⟩
    have ht : normalizedWeight ρ χ = ⊤ := by
      apply eq_top_iff.mpr
      intro x _
      refine (Submodule.mem_iInf _).mpr fun a => Module.End.mem_eigenspace_iff.mpr ?_
      apply e.injective
      rw [map_smul]
      simpa only [rankOneLevi_apply, map_one, Module.End.one_apply] using he a 1 x
    exact ⟨ht, by rw [ht, finrank_top, e.finrank_eq]⟩
  · rintro ⟨ht, hd⟩
    rw [ht, finrank_top] at hd
    have := Module.finite_of_finrank_pos (hd.symm ▸ Module.finrank_pos (R := ℂ) (M := Y))
    let e : Jacquet.Coinvariants ρ (unipotent F) ≃ₗ[ℂ] Y :=
      LinearEquiv.ofFinrankEq _ _ hd
    refine ⟨e, fun a g x => ?_⟩
    have hx : x ∈ normalizedWeight ρ χ := by rw [ht]; trivial
    have ha := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hx a)
    change e (normalizedJacquetAction ρ (upper a 0) x) = _
    rw [ha, map_smul, spZero_eq_one g, map_one, Module.End.one_apply]

/-- A single rank-zero unit rules out two copies of any irreducible residual member. -/
theorem IsPureJacquet.not_double {ρ : Representation ℂ (G F) X} {χ : Quasicharacter F}
    (h : IsPureJacquet ρ χ (spZeroUnit F)) (π : Representation ℂ (SpZero F) Y)
    (hπ : π.IsIrreducible) : ¬IsPureJacquet ρ χ (π.prod π) := by
  rintro ⟨e, _⟩
  obtain ⟨e₁, _⟩ := h
  have hd := e₁.finrank_eq.symm.trans e.finrank_eq
  have hy := (spZero_irreducible_iff π).mp hπ
  have := Module.finite_of_finrank_pos (R := ℂ) (M := Y) (by omega)
  rw [Module.finrank_self, Module.finrank_prod, hy] at hd
  exact absurd hd (by decide)

/-- Two copies of the rank-zero unit for the induction, one for each summand. -/
theorem pureJacquet_of_isCompl {χ : Quasicharacter F}
    {V W : Subrepresentation (principalSeries χ 0)} (h : IsCompl V W) (hV : V ≠ ⊥) (hW : W ≠ ⊥) :
    IsPureJacquet (principalSeries χ 0) χ ((spZeroUnit F).prod (spZeroUnit F)) ∧
    IsPureJacquet V.toRepresentation χ (spZeroUnit F) ∧
    IsPureJacquet W.toRepresentation χ (spZeroUnit F) := by
  have hdim := normalizedWeight_of_isCompl (bruhatJacquet F) h hV hW
  simpa only [isPureJacquet_iff, Module.finrank_prod, Module.finrank_self, one_add_one_eq_two]
    using hdim

end Langlands.Endoscopy.SL2
