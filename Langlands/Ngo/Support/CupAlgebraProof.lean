import Langlands.Ngo.Support.CupAlgebra
import Langlands.Ngo.Support.CupScalarProof
import Langlands.Ngo.Counting.GeometricCompactProof
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Finiteness and naturality of the total comparison -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped DirectSum
open Langlands.Ngo.Counting Langlands.Geometry.Perverse Langlands.CategoryTheory

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

namespace CupAlgebra

lemma finite_sum {F : Type*} [Field F] {M : ℤ → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module F (M i)] (hf : ∀ i, Module.Finite F (M i))
    (hb : ∃ s : Finset ℤ, ∀ i ∉ s, Subsingleton (M i)) : Module.Finite F (⨁ i, M i) := by
  obtain ⟨s, hs⟩ := hb
  let f : (⨁ i, M i) →ₗ[F] ∀ i : s, M i :=
    LinearMap.pi fun i => DirectSum.component F ℤ M i.val
  apply FiniteDimensional.of_injective f
  intro x y h
  apply DFinsupp.ext
  intro i
  by_cases hi : i ∈ s
  · exact congrFun h ⟨i, hi⟩
  · exact (hs i hi).elim _ _

lemma sum_smul {F : Type*} [Field F] {M : ℤ → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module F (M i)] {N : Type*} [AddCommGroup N] [Module F N]
    (e : (⨁ i, M i) ≃+ N) (c : F)
    (hc : ∀ i (x : M i), e (DirectSum.of M i (c • x)) = c • e (DirectSum.of M i x))
    (x : ⨁ i, M i) : e (c • x) = c • e x := by
  induction x using DirectSum.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | of i x => rw [← DirectSum.of_smul, hc]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [Fact (ringChar K).Prime]
  [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K)))
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- The algebra over the coefficient field defined by pullback from the point. -/
abbrev algebra : Algebra (PadicAlgCl ℓ) (cupRing ℓ X) :=
  (cupScalar ℓ X).toAlgebra' (fun c x => (CupScalar.central ℓ X c x).eq)

lemma finite_compact [IsSepClosed K] : Module.Finite (PadicAlgCl ℓ) (compactTotal ℓ X) := by
  have h := geometricCompact ℓ K X
  exact finite_sum h.1 h.2.1

variable (P : Over (Spec (.of K))) [IsProper P.hom]

lemma equiv_of (i : ℤ) (x : compactGroup ℓ P i) :
    properTotalEquiv ℓ P (DirectSum.of (fun j => (compactGroup ℓ P j : Type _)) i x) =
      compactIncl ℓ P i x :=
  DirectSum.map_of (fun j => (properCupEquiv ℓ P j).symm.toAddMonoidHom) i x

section

variable [Algebra (PadicAlgCl ℓ) (cupRing ℓ P)]
  (hs : algebraMap (PadicAlgCl ℓ) (cupRing ℓ P) = cupScalar ℓ P)

include hs in
lemma equiv_smul (c : PadicAlgCl ℓ) (x : compactTotal ℓ P) :
    properTotalEquiv ℓ P (c • x) = c • properTotalEquiv ℓ P x := by
  refine sum_smul (properTotalEquiv ℓ P) c ?_ x
  intro i y
  rw [equiv_of, equiv_of, CupScalar.incl_smul, Algebra.smul_def, hs]

/-- Coefficient-linear form of the proper comparison. -/
def linearEquiv : compactTotal ℓ P ≃ₗ[PadicAlgCl ℓ] cupRing ℓ P where
  __ := properTotalEquiv ℓ P
  map_smul' := equiv_smul ℓ P hs

include hs in
lemma finite_cup [IsSepClosed K] : Module.Finite (PadicAlgCl ℓ) (cupRing ℓ P) := by
  have := finite_compact ℓ P
  exact Module.Finite.equiv (linearEquiv ℓ P hs)

end

variable {P} {Q : Over (Spec (.of K))} [IsProper Q.hom] (h : Q ⟶ P) [IsProper h.left]

lemma incl_natural (i : ℤ) (x : compactGroup ℓ P i) :
    cupPullback ℓ h (compactIncl ℓ P i x) = compactIncl ℓ Q i (compactMap ℓ i h x) := by
  change cupPullback ℓ h (ShiftedEnd.incl _ i ((properCupEquiv ℓ P i).symm x)) =
    ShiftedEnd.incl _ i ((properCupEquiv ℓ Q i).symm (compactMap ℓ i h x))
  rw [ProperCup.cupPullback_incl]
  congr 1
  apply (properCupEquiv ℓ Q i).injective
  rw [ProperCup.naturality, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

lemma natural (x : compactTotal ℓ P) :
    cupPullback ℓ h (properTotalEquiv ℓ P x) = properTotalEquiv ℓ Q (compactTotalMap ℓ h x) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of i x => rw [compactTotalMap, DirectSum.lmap_of, equiv_of, equiv_of, incl_natural]
  | add x y hx hy => simp only [map_add, hx, hy]

lemma bijective [IsSepClosed K] [IsFinite h.left] [IsUniversalHomeomorphism h.left] :
    Function.Bijective (cupPullback ℓ h) := by
  have hb := ((geometricCompact ℓ K P).2.2.2 Q h).1 inferInstance inferInstance
  have hm : Function.Bijective (compactTotalMap ℓ h) :=
    ⟨(DirectSum.lmap_injective _).mpr fun i => (hb i).injective,
      (DirectSum.lmap_surjective _).mpr fun i => (hb i).surjective⟩
  have he : ⇑(cupPullback ℓ h) = properTotalEquiv ℓ Q ∘ compactTotalMap ℓ h ∘
      (properTotalEquiv ℓ P).symm := by
    funext x
    simpa only [Function.comp_apply, AddEquiv.apply_symm_apply] using
      natural ℓ h ((properTotalEquiv ℓ P).symm x)
  rw [he]
  exact (properTotalEquiv ℓ Q).bijective.comp (hm.comp (properTotalEquiv ℓ P).symm.bijective)

end CupAlgebra

theorem cupAlgebra_properties : CupAlgebraStatement.{u} := by
  intro ℓ _ K _ _ _
  constructor
  · intro X _ _ _
    exact ⟨CupAlgebra.algebra ℓ X, rfl⟩
  intro P _
  constructor
  · intro _ hs
    exact ⟨CupAlgebra.equiv_smul ℓ P hs, fun _ => CupAlgebra.finite_cup ℓ P hs⟩
  intro Q _ h _
  exact ⟨CupAlgebra.natural ℓ h, fun _ _ _ => CupAlgebra.bijective ℓ h⟩

end Langlands.Ngo.Support
