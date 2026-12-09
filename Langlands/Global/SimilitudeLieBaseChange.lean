import Langlands.Global.FiniteAdelicLatticeHaar
import Langlands.Global.SimilitudeFiniteLieIndex

/-! # The similitude Lie algebra under scalar extension -/

noncomputable section

open Function Module Set
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global Langlands.Global.RationalLattice

variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B)

section ScalarExtension

attribute [local instance 2000] LieRing.ofAssociativeRing

variable (S : Type) [CommRing S] [Algebra ℚ S]

private theorem baseChange_ker_eq {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (f : V →ₗ[ℚ] W) :
    (LinearMap.ker f).baseChange S = LinearMap.ker (f.baseChange S) :=
  (Module.Flat.ker_lTensor_eq S S f).symm

private theorem scalarLine_baseChange :
    (1 : Submodule ℚ B).baseChange S = (1 : Submodule S (S ⊗[ℚ] B)) := by
  rw [Submodule.one_eq_span, Submodule.baseChange_span, image_singleton, Submodule.one_eq_span]
  rfl

private abbrev lieEquation : B →ₗ[ℚ] (B ⧸ (1 : Submodule ℚ B)) :=
  (1 : Submodule ℚ B).mkQ.comp (LinearMap.id + σ.linear)

private theorem lieAlgebra_eq_lieEquation_ker : σ.lieAlgebra = LinearMap.ker (lieEquation σ) := by
  ext x
  change (∃ q : ℚ, x + σ x = algebraMap ℚ B q) ↔
    (1 : Submodule ℚ B).mkQ (x + σ x) = 0
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ, Submodule.mem_one]
  exact exists_congr fun _ => eq_comm

/-- Extending scalars on the rational Lie algebra gives the Lie algebra of the
similitude group of the extended involution. -/
theorem lieAlgebra_baseChange :
    σ.lieAlgebra.baseChange S = (σ.baseChange S).similitudeLieAlgebra.toSubmodule := by
  ext x
  rw [σ.lieAlgebra_eq_lieEquation_ker, baseChange_ker_eq,
    LinearMap.mem_ker, lieEquation, LinearMap.baseChange_comp, LinearMap.comp_apply,
    LinearMap.baseChange_add, LinearMap.baseChange_id, LinearMap.add_apply, LinearMap.id_apply]
  change (1 : Submodule ℚ B).mkQ.baseChange S (x + σ.baseChange S x) = 0 ↔
    ∃ r : S, x + σ.baseChange S x = algebraMap S (S ⊗[ℚ] B) r
  rw [← LinearMap.mem_ker, ← baseChange_ker_eq, Submodule.ker_mkQ,
    scalarLine_baseChange, Submodule.mem_one]
  exact exists_congr fun _ => eq_comm

/-- The canonical scalar-extension equivalence to the Lie algebra of the extended
similitude group. -/
def lieBaseChangeEquiv : (S ⊗[ℚ] σ.lieAlgebra) ≃ₗ[S] (σ.baseChange S).similitudeLieAlgebra :=
  (Submodule.toBaseChange.toLinearEquiv S σ.lieAlgebra).trans
    (LinearEquiv.ofEq _ _ (σ.lieAlgebra_baseChange S))

@[simp] theorem lieBaseChangeEquiv_val (x : S ⊗[ℚ] σ.lieAlgebra) :
    (σ.lieBaseChangeEquiv S x : S ⊗[ℚ] B) = σ.lieAlgebra.subtype.baseChange S x := rfl

end ScalarExtension

section FiniteAdeles

variable [Module.Finite ℚ B]

local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => (Af ⊗[ℚ] B)

private local instance : TopologicalSpace Bf := moduleTopology Af Bf

/-- Completing the congruence lattice in the Lie algebra and then including it in
the adelic algebra gives the closure of the same lattice in the adelic algebra. -/
theorem image_completedIntegralLattice_eq_completedCongruenceLieLattice
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : N ≠ 0) :
    σ.lieAlgebra.subtype.baseChange Af ''
        (completedIntegralLattice (σ.congruenceLieLatticeInLie Λ N) : Set (Af ⊗[ℚ] σ.lieAlgebra)) =
      (σ.completedCongruenceLieLattice Λ N : Set Bf) := by
  let L := σ.congruenceLieLatticeInLie Λ N
  let : Submodule.IsLattice ℚ L := σ.congruenceLieLatticeInLie_isLattice Λ hfg hspan hN
  let b := finBasis ℤ L
  let c := b.extendOfIsLattice ℚ
  let f := σ.lieAlgebra.subtype
  have hrange : range (fun i => f (c i)) = (f.restrictScalars ℤ ∘ₗ L.subtype) '' range b := by
    rw [← range_comp]
    congr 1
    funext i
    exact congrArg f (Basis.extendOfIsLattice_apply ℚ b i)
  have hc : Submodule.span ℤ (range fun i => f (c i)) = σ.congruenceLieLattice Λ N := by
    rw [hrange, ← Submodule.map_span, b.span_eq, Submodule.map_top, LinearMap.range_comp,
      Submodule.range_subtype]
    exact σ.map_congruenceLieLatticeInLie Λ N
  change f.baseChange Af '' (completedIntegralLattice L : Set (Af ⊗[ℚ] σ.lieAlgebra)) =
    finiteAdelicClosure (σ.congruenceLieLattice Λ N : Set B)
  rw [completedIntegralLattice_eq_adelicIntegralSpan L b, ← hc, finiteAdelicClosure,
    closure_intSpan_diagonal]
  simp only [adelicIntegralSpan, image_image]
  congr 1
  funext a
  simp [c, Fintype.linearCombination_apply, LinearMap.baseChange_tmul]

end FiniteAdeles

end Langlands.Shimura.AlgebraInvolution
