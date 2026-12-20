import Langlands.Ngo.Support.CupGrading
import Langlands.Ngo.Support.CupScalarProof

/-! # The shifted Hom summands as an internal grading -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj DirectSum
open Langlands.Geometry.Perverse Langlands.CategoryTheory Langlands.Ngo.Counting

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

namespace CupGrading

lemma internal {F : Type*} [Field F] {M : ℤ → Type*} [∀ i, AddCommGroup (M i)]
    [Module F (⨁ i, M i)] (H : ℤ → Submodule F (⨁ i, M i))
    (h : ∀ i x, x ∈ H i ↔ ∃ y, DirectSum.of M i y = x) :
    Nonempty (DirectSum.Decomposition H) := by
  let f (i : ℤ) : M i →+ H i := (DirectSum.of M i).codRestrict (H i)
    (fun x => (h i _).mpr ⟨x, rfl⟩)
  let d := DirectSum.toAddMonoid fun i => (DirectSum.of (fun i => H i) i).comp (f i)
  refine ⟨DirectSum.Decomposition.ofAddHom H d ?_ ?_⟩
  · apply DirectSum.addHom_ext
    intro i x
    simp only [d, AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of,
      DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
    rfl
  · apply DirectSum.addHom_ext
    intro i x
    obtain ⟨y, hy⟩ := (h i _).mp x.property
    have he : f i y = x := Subtype.ext hy
    simp only [d, AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, ← hy,
      DirectSum.toAddMonoid_of, he, AddMonoidHom.id_apply]

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [Fact (ringChar K).Prime]
  [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K)))
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [Algebra (PadicAlgCl ℓ) (cupRing ℓ X)]

local notation "U" => 𝟙_ (Db ℓ X.left)

lemma exists_grading (ha : algebraMap (PadicAlgCl ℓ) (cupRing ℓ X) = cupScalar ℓ X) :
    ∃ H, IsCupGrading ℓ X H := by
  let H (i : ℤ) : Submodule (PadicAlgCl ℓ) (cupRing ℓ X) :=
    { carrier := Set.range (ShiftedEnd.incl U i)
      zero_mem' := ⟨0, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, map_add _ _ _⟩
      smul_mem' := by
        rintro c _ ⟨x, rfl⟩
        rw [Algebra.smul_def, ha, CupScalar.scalar_eq, ShiftedEnd.degreeZero_mul_incl]
        exact ⟨_, rfl⟩ }
  exact ⟨H, fun _ _ => Iff.rfl⟩

lemma graded (H : ℤ → Submodule (PadicAlgCl ℓ) (cupRing ℓ X))
    (h : IsCupGrading ℓ X H) : Nonempty (GradedAlgebra H) := by
  obtain ⟨d⟩ := internal (M := cupGroup ℓ X) H h
  refine ⟨{ toDecomposition := d, one_mem := ?_, mul_mem := ?_ }⟩
  · exact (h 0 _).mpr ⟨ShiftedHom.mk₀ 0 rfl (𝟙 U), rfl⟩
  · intro i j x y hx hy
    obtain ⟨a, rfl⟩ := (h i x).mp hx
    obtain ⟨b, rfl⟩ := (h j y).mp hy
    exact (h _ _).mpr ⟨_, (ShiftedEnd.incl_mul i j a b).symm⟩

lemma compact (P : Over (Spec (.of K))) [IsProper P.hom]
    [Algebra (PadicAlgCl ℓ) (cupRing ℓ P)]
    (ha : algebraMap (PadicAlgCl ℓ) (cupRing ℓ P) = cupScalar ℓ P)
    (H : ℤ → Submodule (PadicAlgCl ℓ) (cupRing ℓ P)) (h : IsCupGrading ℓ P H) (i : ℤ) :
    ∃ e : compactGroup ℓ P i ≃ₗ[PadicAlgCl ℓ] H i,
      ∀ x, (e x : cupRing ℓ P) = compactIncl ℓ P i x := by
  let f : compactGroup ℓ P i →ₗ[PadicAlgCl ℓ] cupRing ℓ P :=
    { compactIncl ℓ P i with
      map_smul' := fun c x => by
        change compactIncl ℓ P i (c • x) = c • compactIncl ℓ P i x
        rw [Algebra.smul_def, ha, CupScalar.incl_smul] }
  let g := f.codRestrict (H i) (fun x => (h i _).mpr ⟨(properCupEquiv ℓ P i).symm x, rfl⟩)
  have inj : Function.Injective g := by
    intro x y hxy
    apply (properCupEquiv ℓ P i).symm.injective
    apply DirectSum.of_injective (β := cupGroup ℓ P) i
    exact congrArg Subtype.val hxy
  have surj : Function.Surjective g := by
    intro x
    obtain ⟨y, hy⟩ := (h i _).mp x.property
    refine ⟨properCupEquiv ℓ P i y, Subtype.ext ?_⟩
    change ShiftedEnd.incl _ i ((properCupEquiv ℓ P i).symm (properCupEquiv ℓ P i y)) = _
    rw [AddEquiv.symm_apply_apply, hy]
  exact ⟨LinearEquiv.ofBijective g ⟨inj, surj⟩, fun _ => rfl⟩

end CupGrading

theorem cupGrading : CupGradingStatement.{u} := by
  intro ℓ _ K _ _ _
  refine ⟨?_, CupGrading.compact ℓ⟩
  intro X _ _ _ _ ha
  refine ⟨CupGrading.exists_grading ℓ X ha, fun H h => ⟨CupGrading.graded ℓ X H h, ?_⟩⟩
  intro Y _ _ _ _ f J hj i x hx
  obtain ⟨y, rfl⟩ := (h i x).mp hx
  exact (hj i _).mpr ⟨_, (ProperCup.cupPullback_incl ℓ f i y).symm⟩

end Langlands.Ngo.Support
