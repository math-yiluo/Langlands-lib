import Langlands.AlgebraicGeometry.EtaleNormalLocallyIrreducible
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Pi

/-! # A common finite étale splitting domain -/

set_option autoImplicit false
noncomputable section

universe u v
open scoped TensorProduct

namespace Langlands.Algebra.FiniteEtaleSplitCover

variable {R : Type u} [CommRing R]

/-- A splitting persists up a tower of commutative algebras. -/
theorem split_tower (T U B : Type u) [CommRing T] [CommRing U] [CommRing B]
    [Algebra R T] [Algebra R U] [Algebra T U] [IsScalarTower R T U] [Algebra R B]
    (h : Algebra.IsFiniteSplit T (T ⊗[R] B)) : Algebra.IsFiniteSplit U (U ⊗[R] B) := by
  obtain ⟨n, ⟨e⟩⟩ := h.nonempty_algEquiv_fun
  let a := Algebra.TensorProduct.cancelBaseChange R T U U B
  let b := Algebra.TensorProduct.congr (AlgEquiv.refl : U ≃ₐ[U] U) e
  let c := Algebra.TensorProduct.piRight T U U (fun _ : Fin n => T)
  let d := AlgEquiv.piCongrRight (fun _ : Fin n => Algebra.TensorProduct.rid T U U)
  exact ⟨n, ⟨a.symm.trans (b.trans (c.trans d))⟩⟩

variable {ι : Type v} (R) (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
  [∀ i, Module.Finite R (B i)] [∀ i, Module.Free R (B i)] [∀ i, Algebra.Etale R (B i)]

private theorem exists_cover_finset [Nontrivial R] (s : Finset ι) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T) (_ : Nontrivial T)
      (_ : Module.Finite R T) (_ : Algebra.Etale R T),
      ∀ i ∈ s, Algebra.IsFiniteSplit T (T ⊗[R] B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨T, _, _, _, _, _, hT⟩ := ih
    obtain ⟨U, _, _, _, _, _, hU⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale
      (Module.rankAtStalk_eq_finrank_of_free (R := T) (M := T ⊗[R] B i))
    let _ : Algebra R U := ((algebraMap T U).comp (algebraMap R T)).toAlgebra
    have : IsScalarTower R T U := IsScalarTower.of_algebraMap_eq' rfl
    have : Nontrivial U := (Algebra.TensorProduct.lid T U).symm.toEquiv.nontrivial
    refine ⟨U, inferInstance, inferInstance, inferInstance, Module.Finite.trans T U,
      Algebra.Etale.comp R T U, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Algebra.IsFiniteSplit.of_algEquiv (Algebra.TensorProduct.cancelBaseChange R T U U _)
    · exact split_tower T U (B j) (hT j hj)

/-- A finite family of finite free étale algebras over a normal domain admits a
common finite étale splitting algebra which is itself a normal domain. -/
theorem exists_domain [IsDomain R] [IsIntegrallyClosed R] [Finite ι] :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : IsDomain S)
      (_ : IsIntegrallyClosed S) (_ : Module.Finite R S) (_ : Algebra.Etale R S),
      ∀ i, Algebra.IsFiniteSplit S (S ⊗[R] B i) := by
  let := Fintype.ofFinite ι
  obtain ⟨T, _, _, _, _, _, hT⟩ := exists_cover_finset R B Finset.univ
  obtain ⟨q, hq⟩ := Ideal.exists_maximal T
  obtain ⟨e, he, -, hd, hn⟩ := Langlands.AlgebraicGeometry.EtaleNormalLocallyIrreducible.exists_isIdempotentElem_isDomain_isIntegrallyClosed R q
  let S := Localization.Away e
  have : Module.Finite T S := Module.Finite.of_surjective (Algebra.linearMap T S)
    (IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem e he)
  exact ⟨S, inferInstance, inferInstance, hd, hn, Module.Finite.trans T S, inferInstance,
    fun i => split_tower T S (B i) (hT i (Finset.mem_univ _))⟩

/-- A common normal splitting domain, with its finite étale structure. -/
structure DomainCover where
  S : Type u
  [ring : CommRing S]
  [algebra : Algebra R S]
  [domain : IsDomain S]
  [normal : IsIntegrallyClosed S]
  [finite : Module.Finite R S]
  [etale : Algebra.Etale R S]
  split (i : ι) : Algebra.IsFiniteSplit S (S ⊗[R] B i)

attribute [instance] DomainCover.ring DomainCover.algebra DomainCover.domain DomainCover.normal
  DomainCover.finite DomainCover.etale

/-- Choose one common splitting domain for a finite family. -/
def domainCover [IsDomain R] [IsIntegrallyClosed R] [Finite ι] : DomainCover R B := by
  apply Classical.choice
  obtain ⟨S, _, _, _, _, _, _, hs⟩ := exists_domain R B
  exact ⟨{ S := S, split := hs }⟩

end Langlands.Algebra.FiniteEtaleSplitCover
