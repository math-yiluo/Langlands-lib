import Langlands.Endoscopy.CoTempered.StarScalar

/-! # Scalar extraction on the image of the selected standard -/

namespace Langlands.Endoscopy.CoTempered
universe u g r i o

/-- Two scalars agree once they act identically on the image of the selected
inclusion: the irreducible model has a nonzero vector, kept nonzero by the
injective inclusion. -/
private theorem eq_of_action {D : StarData.{u,g,r,i,o}} {a b : ℂ}
    (h : ∀ v, a • D.incl v = b • D.incl v) : a = b := by
  have hi : D.π.IsIrreducible :=
    (D.ambient.packet.label D.ambient.occ).val.exists_eq.choose_spec.choose
  have := (Representation.irreducible_iff_isSimpleModule_asModule _).mp hi
  have := IsSimpleModule.nontrivial (MonoidAlgebra ℂ D.G) D.π.representation.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : D.π.representation.asModule)
  have hn : D.incl v ≠ 0 := fun e => hv (D.injective (e.trans (map_zero D.incl).symm))
  exact smul_left_injective ℂ hn (h v)

/-- The path identity restricted to a standard module detects the character
on the entire image. -/
theorem starScalar : StarScalarStatement.{u,g,r,i,o} := by
  intro D M hs c hc hpath
  let b := if Even D.b then (1 : ℂ) else D.residualValue
  have act : ∀ y, M.paired (D.incl y) = (c * b) • D.incl y := by
    intro y
    obtain ⟨v, hv⟩ := hs.1.symm ▸ (Set.mem_range_self y : D.incl y ∈ Set.range D.incl)
    change M.vertical (M.into v) = D.incl y at hv
    rw [← hv, hpath, hs.2, map_smul, smul_smul]
  have he : M.Acts ↔ c * b = D.ambientValue := by
    constructor
    · intro h
      exact eq_of_action (D := D) fun v => (act v).symm.trans (h v)
    · intro h v
      rw [act, h]
  have hb : D.residualValue ≠ 0 := (AddChar.val_isUnit _ _).ne_zero
  rw [he, StarData.Equation]
  have hext : ∀ z, LocalFactor.ExtendsAtZero D.factors.ratio z ↔ c = z := by
    intro z
    exact ⟨hc.unique, fun h => h ▸ hc⟩
  rw [hext]
  by_cases h : Even D.b
  · simp only [b, ite_eq_left h, mul_one]
  · simp only [b, ite_eq_right h, eq_div_iff hb]

end Langlands.Endoscopy.CoTempered
