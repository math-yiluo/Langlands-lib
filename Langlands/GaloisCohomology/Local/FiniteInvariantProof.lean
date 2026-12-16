import Langlands.GaloisCohomology.Local.FiniteInvariant

/-! # The relative invariant and the normalized fundamental class -/

namespace Langlands.GaloisCohomology.Local

open ClassFieldTheory.Local BrauerComparison
open scoped TensorProduct

universe u v

variable (F E : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- Splitting over a finite extension is detected by the degree times the invariant. -/
private theorem degree_smul_invariant_eq_zero_iff (A : CSA.{u, u} F) :
    Module.finrank F E • localBrauerInvariant F (Brauer.classOf A) = 0 ↔
      Brauer.IsSplit (Brauer.baseChange E A) := by
  let := LocalField.FiniteExtension.normedField F E
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.isLocalField F E
  let := spectralFiniteExtension_valuativeExtension F E
  rw [← localBrauerInvariant_scalarExtension F E (spectralFiniteExtension_algebraMap_continuous F E),
    Brauer.scalarExtension_classOf, localBrauerInvariant_eq_zero_iff]

variable (K : Type u) [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
  [IsSepClosure F K] [IsGalois F E]

/-- A matrix splitting over `E` computes the finite invariant in the given closure `K`. -/
theorem finiteInvariant_relativeClass (A : CSA.{u, u} F)
    {I : Type v} [Fintype I] [DecidableEq I] [Nonempty I]
    (e : E ⊗[F] A ≃ₐ[E] Matrix I I E) :
    finiteInvariant F E K (relativeClass e) = localBrauerInvariant F (Brauer.classOf A) := by
  change invariant F K ((unitsModuleContinuousEquiv F K 2).symm
    (relativeToContinuous F E K 2 (relativeClass e))) = _
  rw [← brauerContinuousEquiv_at_chart F K A E e]
  exact invariant_brauerEquiv F K (Brauer.classOf A)

/-- A vanishing relative invariant forces the descended algebra to split over `F`. -/
theorem finiteInvariant_injective : Function.Injective (finiteInvariant F E K) := by
  classical
  apply (injective_iff_map_eq_zero _).2
  intro a
  obtain ⟨A, e, rfl⟩ := exists_relativeClass_eq (K := F) (L := E) a
  rw [finiteInvariant_relativeClass F E K A e, localBrauerInvariant_eq_zero_iff]
  rintro ⟨m, hm, ⟨f⟩⟩
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact (relativeClass_eq_of_indices e (CentralSimple.splitPresentationChart (L := E) f)).trans
    (relativeClass_eq_zero_of_split _ f)

/-- The image of the relative invariant is the subgroup killed by the degree. -/
theorem mem_range_finiteInvariant_iff (q : RationalModIntegers) :
    q ∈ Set.range (finiteInvariant F E K) ↔ Module.finrank F E • q = 0 := by
  classical
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨A, e, rfl⟩ := exists_relativeClass_eq (K := F) (L := E) a
    rw [finiteInvariant_relativeClass F E K A e, degree_smul_invariant_eq_zero_iff]
    exact ⟨Fintype.card Gal(E/F), Fintype.card_pos,
      ⟨e.trans (Matrix.reindexAlgEquiv E E (Fintype.equivFin Gal(E/F)))⟩⟩
  · obtain ⟨x, rfl⟩ := (localBrauerInvariant F).surjective q
    induction x using Quotient.inductionOn with
    | _ A =>
      intro h
      obtain ⟨m, hm, ⟨e⟩⟩ := (degree_smul_invariant_eq_zero_iff F E A).mp h
      have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
      let f : E ⊗[F] A ≃ₐ[E] Matrix (Fin m) (Fin m) E := e
      exact ⟨relativeClass f, finiteInvariant_relativeClass F E K A f⟩

/-- There is a unique relative class with invariant `1 / [E : F]` modulo the integers. -/
theorem existsUnique_finiteFundamentalClass : ∃! a, IsFiniteFundamentalClass F E K a := by
  have h : Module.finrank F E • rationalClass (1 / (Module.finrank F E : ℚ)) = 0 := by
    rw [← map_nsmul, nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'),
      ClassFieldTheory.Global.FundamentalClass.rationalClass_eq_zero_iff]
    exact ⟨1, Int.cast_one⟩
  obtain ⟨a, ha⟩ := (mem_range_finiteInvariant_iff F E K _).mpr h
  exact ⟨a, ha, fun b hb => finiteInvariant_injective F E K (hb.trans ha.symm)⟩

/-- Restriction to a compatible intermediate local field multiplies the invariant by its
relative degree over the base. -/
theorem finiteInvariant_relativeRestriction (L : Type u) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
    [FiniteDimensional F L] [Algebra L E] [Algebra L K] [IsScalarTower F L E]
    [IsScalarTower F L K] [IsScalarTower L E K] [IsSepClosure L K] [FiniteDimensional L E]
    [IsGalois L E] (hcont : Continuous (algebraMap F L)) (a : relativeCohomology F E 2) :
    finiteInvariant L E K (relativeRestriction F L E 2 a) =
      Module.finrank F L • finiteInvariant F E K a := by
  classical
  obtain ⟨A, e, rfl⟩ := exists_relativeClass_eq (K := F) (L := E) a
  have hres := relativeClass_baseChangeSplittingChart (A := A) L E e
  rw [← relativeClass_enlargedSplittingChart (A := A) E e,
    relativeClass_eq (enlargedSplittingChart (A := A) E e) e] at hres
  rw [finiteInvariant_relativeClass F E K A e, ← localBrauerInvariant_scalarExtension F L hcont,
    Brauer.scalarExtension_classOf, ← hres]
  exact finiteInvariant_relativeClass L E K (Brauer.baseChange L A)
    (baseChangeSplittingChart (A := A) L E e)

/-- The finite local invariant, its image, the fundamental class and the restriction law. -/
theorem finiteInvariantStatement : FiniteInvariantStatement.{u} := by
  intro F E K _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨finiteInvariant_injective F E K, mem_range_finiteInvariant_iff F E K,
    existsUnique_finiteFundamentalClass F E K, finiteInvariant_relativeRestriction F E K⟩

end Langlands.GaloisCohomology.Local
