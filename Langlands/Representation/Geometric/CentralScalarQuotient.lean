import Langlands.Representation.Category.ExactFunctor
import Langlands.Representation.Category.FiniteLengthHelpers
import Langlands.Representation.CompactCoefficient.CentralCharacterQuotient
import Langlands.Representation.ScalarSubReduction

/-! # Quotients for a prescribed central scalar -/

noncomputable section

open CategoryTheory

namespace Langlands.SmoothRep

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  (z : Subgroup.center G) (c : ℂ)

private def scalarDefect (A : SmoothRep.{0, uG, uV} ℂ G) : A ⟶ A :=
  ofHom (ScalarSubReduction.centralDefect A.representation z c)

private theorem scalarDefect_comm {A B : SmoothRep.{0, uG, uV} ℂ G}
    (f : A ⟶ B) (v : A) :
    hom (scalarDefect z c B) (hom f v) = hom f (hom (scalarDefect z c A) v) := by
  change B.representation z (hom f v) - c • hom f v =
    hom f (A.representation z v - c • v)
  rw [map_sub, map_smul, (hom f).isIntertwining]

/-- The quotient on which the central element `z` acts by the prescribed scalar `c`. -/
def centralScalarQuotient (A : SmoothRep.{0, uG, uV} ℂ G) : SmoothRep.{0, uG, uV} ℂ G :=
  cokernel (scalarDefect z c A)

private theorem not_surjective_scalarDefect {A W : SmoothRep.{0, uG, uV} ℂ G}
    (hA : A.HasFiniteLength) [Nontrivial W] (hW : W.IsSubquotient A)
    (hscalar : ∀ w : W, W.representation z w = c • w) :
    ¬ Function.Surjective (hom (scalarDefect z c A)) := by
  intro hsurj
  have : IsNoetherian (MonoidAlgebra ℂ G) A.representation.asModule :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hA).1
  have hinj : Function.Injective (hom (scalarDefect z c A)) :=
    IsNoetherian.injective_of_surjective_endomorphism
      (Representation.IntertwiningMap.equivLinearMapAsModule _ _ (hom (scalarDefect z c A))) hsurj
  obtain ⟨S, i, q, hi, hq⟩ := isSubquotient_iff_exists.mp hW
  have hS := CentralCharacterQuotient.hasFiniteLength_of_injective hA i hi
  have : IsArtinian (MonoidAlgebra ℂ G) S.representation.asModule :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hS).2
  have hinjS : Function.Injective (hom (scalarDefect z c S)) := by
    intro a b hab
    apply hi
    apply hinj
    rw [scalarDefect_comm z c i, scalarDefect_comm z c i, hab]
  have hsurjS : Function.Surjective (hom (scalarDefect z c S)) :=
    IsArtinian.surjective_of_injective_endomorphism
      (Representation.IntertwiningMap.equivLinearMapAsModule _ _ (hom (scalarDefect z c S))) hinjS
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨s, rfl⟩ := hq w
  obtain ⟨v, rfl⟩ := hsurjS s
  apply hw
  rw [← scalarDefect_comm z c q]
  change W.representation z (hom q v) - c • hom q v = 0
  rw [hscalar, sub_self]

/-- If finite-length `A` has a nonzero subquotient on which `z` acts by `c`,
then it has an irreducible quotient on which `z` acts by `c`. -/
theorem exists_irreducible_quotient_of_scalar_subquotient
    {A W : SmoothRep.{0, uG, uV} ℂ G} (hA : A.HasFiniteLength)
    [Nontrivial W] (hW : W.IsSubquotient A)
    (hscalar : ∀ w : W, W.representation z w = c • w) :
    ∃ B : SmoothRep.{0, uG, uV} ℂ G, B.IsIrreducible ∧ B.IsQuotient A ∧
      ∀ b : B, B.representation z b = c • b := by
  classical
  let T := scalarDefect z c A
  let p : A ⟶ centralScalarQuotient z c A := cokernelπ T
  have hp : Function.Surjective (hom p) := mkQ_surjective A _
  obtain ⟨a, ha⟩ : ∃ a : A, ¬ ∃ x, hom T x = a := by
    simpa only [Function.Surjective, not_forall] using
      not_surjective_scalarDefect z c hA hW hscalar
  have hpa : hom p a ≠ 0 := by
    intro h
    apply ha
    exact (Submodule.Quotient.mk_eq_zero _).mp h
  let : Nontrivial (centralScalarQuotient z c A) := ⟨⟨hom p a, 0, hpa⟩⟩
  have hQ := CentralCharacterQuotient.hasFiniteLength_of_surjective hA p hp
  obtain ⟨B, hB, q, hq⟩ := Classification.SegmentHeadSupport.exists_irreducible_quotient hQ
  have hqp : Function.Surjective (hom (p ≫ q)) := hq.comp hp
  refine ⟨B, hB, ⟨p ≫ q, hqp⟩, ?_⟩
  intro b
  obtain ⟨v, rfl⟩ := hqp b
  apply sub_eq_zero.mp
  change hom (scalarDefect z c B) (hom (p ≫ q) v) = 0
  rw [scalarDefect_comm z c (p ≫ q)]
  have hzero : T ≫ (p ≫ q) = 0 := by
    have hcomp := comp_cokernelπ_assoc T (show cokernel T ⟶ B from q)
    rw [Limits.zero_comp] at hcomp
    exact hcomp
  exact congrArg (fun f : A ⟶ B => hom f v) hzero

end Langlands.SmoothRep
