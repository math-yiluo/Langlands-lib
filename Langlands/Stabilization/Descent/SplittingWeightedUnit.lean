import Langlands.Endoscopy.Weighted.SemisimpleExtension
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RepresentationTheory.Basic

/-! # Splitting the weighted unit comparison over a finite set of places -/

namespace Langlands.Stabilization.Descent

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.Unramified
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct Classical

universe u v w t s l z

/-- Parallel Levi descent for the transferred and endoscopic forms at a place
where the datum is unramified. Each summand has the regular scalar identity
and the semisimple extension data of the local weighted comparison. -/
def UnramifiedUnitExpansion {D : Type z} [AddCommGroup D] [Module ℂ D]
    (r e : Module.Dual ℂ D) : Prop :=
  ∃ (F : Type t) (_ : Field F) (_ : ValuativeRel F) (_ : TopologicalSpace F)
    (_ : IsNonarchimedeanLocalField F) (_ : CharZero F)
    (I : Type w) (_ : Fintype I) (P : I → RegularData.{u,v,w,t} F)
    (H : ∀ i, ClassData.{u,v,w,t,s,l} (P i)) (c : I → ℝ)
    (δ : ∀ i, D →ₗ[ℂ] Module.Dual ℂ (P i).B.Q),
    RegularData.OnRegular P ∧
    (∀ i, (H i).LocalExpansions ∧ Nonempty (ClassShifts (H i))) ∧
    (∀ i x, δ i x ∈ geometric (P i).B (H i).stableFilter) ∧
    (∀ x, r x = ∑ i, (c i : ℂ) * (P i).transferred (δ i x)) ∧
    (∀ x, e x = ∑ i, (c i : ℂ) * (P i).endoscopic (δ i x))

/-- A ramified Levi summand at a good ambient place. The transferred
distributions have nontrivial compact character and weighted evaluation
at the unit is invariant under the compact action on these distributions. -/
def RamifiedUnitTerm {D : Type z} [AddCommGroup D] [Module ℂ D]
    (r : Module.Dual ℂ D) : Prop :=
  ∃ (A B : Tests.{u,v}) (R : Ordinary A) (T : A.Q →ₗ[ℂ] B.Q)
    (δ : D →ₗ[ℂ] Module.Dual ℂ B.Q)
    (C : Type u) (_ : Group C) (χ : C →* ℂˣ) (π : Representation ℂ C (Module.Dual ℂ A.Q)),
    χ ≠ 1 ∧
    (∀ g x, (χ g : ℂ) • π g (T.dualMap (δ x)) = T.dualMap (δ x)) ∧
    (∀ g x, R.r (π g (T.dualMap (δ x))) = R.r (T.dualMap (δ x))) ∧
    (∀ x, r x = R.transferred T (δ x))

/-- Ordinary Levi descent at a good place where the datum is ramified. -/
def RamifiedUnitExpansion {D : Type z} [AddCommGroup D] [Module ℂ D]
    (r : Module.Dual ℂ D) : Prop :=
  ∃ (I : Type w) (_ : Fintype I) (c : I → ℝ) (a : I → Module.Dual ℂ D),
    (∀ i, RamifiedUnitTerm.{u,v,z} (a i)) ∧
    (∀ x, r x = ∑ i, (c i : ℂ) * a i x)

/-- The local reduction and finite-place tensor comparison of MW VII.2.1–2.
The ordinary and endoscopic splitting identities are imposed on pure tensors.
No endoscopic splitting is required when the datum is ramified in `U`. -/
def SplittingWeightedUnitStatement : Prop :=
  ∀ {U : Type w} [Fintype U] (good : U → Prop)
    (L : U → Type w) [∀ v, Fintype (L v)] (weight : (∀ v, L v) → ℝ)
    (D A : U → Type z) [∀ v, AddCommGroup (D v)] [∀ v, Module ℂ (D v)]
    [∀ v, AddCommGroup (A v)] [∀ v, Module ℂ (A v)]
    (T : ∀ v, D v →ₗ[ℂ] A v)
    (r : ∀ v, L v → Module.Dual ℂ (A v)) (e : ∀ v, L v → Module.Dual ℂ (D v))
    (R : Module.Dual ℂ (⨂[ℂ] v, A v)) (E : Module.Dual ℂ (⨂[ℂ] v, D v)),
    (∀ v, good v → ∀ j, UnramifiedUnitExpansion.{u,v,w,t,s,l,z}
      ((r v j).comp (T v)) (e v j)) →
    (∀ v, ¬good v → ∀ j, RamifiedUnitExpansion.{u,v,w,z} ((r v j).comp (T v))) →
    (∀ a, R (PiTensorProduct.tprod ℂ a) =
      ∑ j : ∀ v, L v, (weight j : ℂ) * ∏ v, r v (j v) (a v)) →
    ((∀ v, good v) → ∀ d, E (PiTensorProduct.tprod ℂ d) =
      ∑ j : ∀ v, L v, (weight j : ℂ) * ∏ v, e v (j v) (d v)) →
    (∀ v j, (good v → (r v j).comp (T v) = e v j) ∧
      (¬good v → (r v j).comp (T v) = 0)) ∧
    ((∀ v, good v) → R.comp (PiTensorProduct.map T) = E) ∧
    (¬(∀ v, good v) → R.comp (PiTensorProduct.map T) = 0)

end Langlands.Stabilization.Descent
