import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Endomorphisms on a subquotient

Endomorphisms stabilizing two submodules act on the quotient of the first
submodule by their intersection. Taking the induced action is an algebra
homomorphism.
-/

noncomputable section

open Module Polynomial

namespace Langlands.Algebra

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Endomorphisms preserving both of the specified submodules. -/
def submodulePairStabilizer (U N : Submodule K V) : Subalgebra K (End K V) where
  carrier := {A | (∀ v ∈ U, A v ∈ U) ∧ (∀ v ∈ N, A v ∈ N)}
  mul_mem' hA hB :=
    ⟨fun v hv => hA.1 _ (hB.1 v hv), fun v hv => hA.2 _ (hB.2 v hv)⟩
  add_mem' hA hB :=
    ⟨fun v hv => U.add_mem (hA.1 v hv) (hB.1 v hv),
      fun v hv => N.add_mem (hA.2 v hv) (hB.2 v hv)⟩
  algebraMap_mem' c := ⟨fun _ hv => U.smul_mem c hv, fun _ hv => N.smul_mem c hv⟩
  one_mem' := ⟨fun _ h => h, fun _ h => h⟩
  zero_mem' := ⟨fun _ _ => U.zero_mem, fun _ _ => N.zero_mem⟩

theorem mem_submodulePairStabilizer_iff (U N : Submodule K V) (A : End K V) :
    A ∈ submodulePairStabilizer U N ↔ (∀ v ∈ U, A v ∈ U) ∧ (∀ v ∈ N, A v ∈ N) :=
  Iff.rfl

variable (U N : Submodule K V)

local notation "P" => N.comap U.subtype

private def subquotientMap (A : submodulePairStabilizer U N) : End K (U ⧸ P) :=
  (P).mapQ P ((A : End K V).restrict A.2.1) (fun u hu => A.2.2 (u : V) hu)

/-- Restriction to `U` followed by passage to the quotient by `U ∩ N`
preserves the endomorphism algebra operations. -/
def subquotientEndomorphism : submodulePairStabilizer U N →ₐ[K] End K (U ⧸ P) where
  toFun := subquotientMap U N
  map_one' := by
    ext v
    rfl
  map_mul' A B := by
    ext v
    rfl
  map_zero' := by
    ext v
    rfl
  map_add' A B := by
    ext v
    rfl
  commutes' c := by
    ext v
    rfl

@[simp]
theorem subquotientEndomorphism_mkQ (A : submodulePairStabilizer U N) (v : U) :
    subquotientEndomorphism U N A ((P).mkQ v) = (P).mkQ ((A : End K V).restrict A.2.1 v) :=
  rfl

theorem subquotientEndomorphism_aeval_mkQ_eq_zero_iff
    (A : submodulePairStabilizer U N) (q : K[X]) (v : U) :
    aeval (subquotientEndomorphism U N A) q ((P).mkQ v) = 0 ↔
      aeval (A : End K V) q (v : V) ∈ N := by
  rw [aeval_algHom_apply (subquotientEndomorphism U N) A q,
    subquotientEndomorphism_mkQ, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  change ((aeval A q : submodulePairStabilizer U N) : End K V) (v : V) ∈ N ↔ _
  rw [aeval_subalgebra_coe]

end Langlands.Algebra
