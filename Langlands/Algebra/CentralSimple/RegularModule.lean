import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-! # Recognition of the regular module of a simple algebra -/

noncomputable section

universe u v w

open scoped TensorProduct

namespace Langlands.CentralSimple

/-- A finite dimensional left module for a simple algebra is regular if its
dimension over the base field equals that of the algebra. -/
theorem nonempty_regularModuleEquiv_of_finrank_eq {K A : Type u} [Field K] [Ring A]
    [Algebra K A] [FiniteDimensional K A] [IsSimpleRing A]
    (V : Type v) [AddCommGroup V] [Module K V] [Module A V]
    [IsScalarTower K A V] [FiniteDimensional K V] (h : Module.finrank K A = Module.finrank K V) :
    Nonempty (A ≃ₗ[A] V) := by
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  let : Module.Finite A V := Module.Finite.of_restrictScalars_finite K A V
  obtain ⟨S, hS⟩ := IsAtomic.exists_atom (Submodule A (A × V))
  let : IsSimpleModule A S := isSimpleModule_iff_isAtom.mpr hS
  let : Nontrivial S := IsSimpleModule.nontrivial A S
  let : FiniteDimensional K S := Module.Finite.of_injective
    (S.restrictScalars K).subtype Subtype.val_injective
  have htyp := IsSimpleRing.isIsotypic A (A × V) S
  obtain ⟨m, ⟨e⟩⟩ := (htyp.of_injective (LinearMap.inl A A V) LinearMap.inl_injective).linearEquiv_fun
  obtain ⟨n, ⟨f⟩⟩ := (htyp.of_injective (LinearMap.inr A A V) LinearMap.inr_injective).linearEquiv_fun
  rw [(e.restrictScalars K).finrank_eq, (f.restrictScalars K).finrank_eq] at h
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  have hs : 0 < Module.finrank K S := Module.finrank_pos
  have hmn : m = n := Nat.eq_of_mul_eq_mul_right hs h
  subst n
  exact ⟨e.trans f.symm⟩

/-- A scalar-extended comparison detects the dimension needed to choose
a regular-module isomorphism over the original algebra. -/
def regularModuleEquivOfBaseChange {K A : Type u} [Field K] [Ring A]
    [Algebra K A] [FiniteDimensional K A] [IsSimpleRing A]
    {V : Type v} [AddCommGroup V] [Module K V] [Module A V]
    [IsScalarTower K A V] [FiniteDimensional K V]
    {S : Type w} [CommRing S] [Nontrivial S] [Algebra K S]
    (e : S ⊗[K] A ≃ₗ[S] S ⊗[K] V) : A ≃ₗ[A] V :=
  (nonempty_regularModuleEquiv_of_finrank_eq V (show Module.finrank K A = Module.finrank K V by
    simpa only [Module.finrank_baseChange] using e.finrank_eq)).some

end Langlands.CentralSimple
