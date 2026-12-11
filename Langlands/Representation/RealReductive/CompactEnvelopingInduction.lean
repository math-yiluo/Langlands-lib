import Langlands.Algebra.InducedAlgebraModule
import Langlands.Algebra.LieEnvelopingEquiv
import Langlands.Representation.RealReductive.AdmissibleCenterFinite
import Langlands.Representation.RealReductive.Vogan.CompactTypes

/-! # Enveloping induction from a compact pair -/

open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.CompactEnvelopingInduction

open Langlands.Archimedean.HarishChandraPair UniversalEnvelopingAlgebra
open Langlands.Algebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "B" => UniversalEnvelopingAlgebra ℂ R.kAlgebra

/-- The algebra homomorphism induced by `𝔨_ℂ ↪ 𝔤_ℂ`. -/
def compactInclusion (R : RealReductiveGroup 𝔸 G) :
    UniversalEnvelopingAlgebra ℂ R.kAlgebra →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra :=
  LieEnvelopingEquiv.map R.kAlgebra.incl

variable (E : ModuleRep.{v, u, w} R.compactPair)

/-- The compact Lie algebra action extended to `U(𝔨_ℂ)`. -/
def coefficientAction : B →ₐ[ℂ] Module.End ℂ E.Space := lift ℂ E.lieAction

/-- The space induced from the compact pair module `E`. -/
abbrev Space := InducedAlgebraModule.Space (compactInclusion R) (coefficientAction E)

/-- The `K`-action on `U(𝔤_ℂ)` induced from the adjoint action. -/
def adjointRepresentation (R : RealReductiveGroup 𝔸 G) :
    Representation ℂ R.maximalCompact (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) where
  toFun k := (R.envelopingAdjoint (k : G)).toLinearMap
  map_one' := by
    ext a
    change R.envelopingAdjoint 1 a = a
    rw [map_one]
    rfl
  map_mul' k l := by
    ext a
    change R.envelopingAdjoint ((k : G) * l) a =
      R.envelopingAdjoint (k : G) (R.envelopingAdjoint (l : G) a)
    rw [map_mul]
    rfl

private def compactAdjoint (k : R.maximalCompact) : R.kAlgebra →ₗ⁅ℂ⁆ R.kAlgebra where
  toLinearMap := R.compactPair.ad k
  map_lie' := fun {X Y} => R.compactPair.ad_lie k X Y

private def compactEnvelopingAdjoint (k : R.maximalCompact) : B →ₐ[ℂ] B :=
  LieEnvelopingEquiv.map (compactAdjoint k)

private theorem adjoint_inclusion (k : R.maximalCompact) (b : B) :
    R.envelopingAdjoint (k : G) (compactInclusion R b) =
      compactInclusion R (compactEnvelopingAdjoint k b) := by
  have h : (R.envelopingAdjoint (k : G)).toAlgHom.comp (compactInclusion R) =
      (compactInclusion R).comp (compactEnvelopingAdjoint k) := by
    apply envelopingAlgHom_ext
    intro Z
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, compactInclusion, compactEnvelopingAdjoint,
      LieEnvelopingEquiv.map_generator, RealReductiveGroup.envelopingAdjoint_ι]
    rw [← pairAdjoint_eq_complexAdjoint R]
    rfl
  exact DFunLike.congr_fun h b

private theorem coefficientAction_adjoint (k : R.maximalCompact) (b : B) (e : E.Space) :
    E.groupAction k (coefficientAction E b e) =
      coefficientAction E (compactEnvelopingAdjoint k b) (E.groupAction k e) := by
  let F := (repEquiv R E.groupAction k).conjAlgEquiv ℂ
  have h : F.toAlgHom.comp (coefficientAction E) =
      (coefficientAction E).comp (compactEnvelopingAdjoint k) := by
    apply envelopingAlgHom_ext
    intro Z
    ext e'
    change E.groupAction k (coefficientAction E (ι ℂ Z) (E.groupAction k⁻¹ e')) =
      coefficientAction E (compactEnvelopingAdjoint k (ι ℂ Z)) e'
    simp only [coefficientAction, compactEnvelopingAdjoint, LieEnvelopingEquiv.map_generator,
      lift_ι_apply]
    rw [E.isGKModule.2.2.2, ← Module.End.mul_apply (E.groupAction k) (E.groupAction k⁻¹),
      ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
    rfl
  have he := DFunLike.congr_fun h b
  have he' := LinearMap.congr_fun he (E.groupAction k e)
  change E.groupAction k (coefficientAction E b (E.groupAction k⁻¹ (E.groupAction k e))) =
    coefficientAction E (compactEnvelopingAdjoint k b) (E.groupAction k e) at he'
  rwa [← Module.End.mul_apply (E.groupAction k⁻¹) (E.groupAction k), ← map_mul,
    inv_mul_cancel, map_one, Module.End.one_apply] at he'

private theorem relations_le_comap (k : R.maximalCompact) :
    InducedAlgebraModule.relations (compactInclusion R) (coefficientAction E) ≤
      (InducedAlgebraModule.relations (compactInclusion R) (coefficientAction E)).comap
        (((adjointRepresentation R).tprod E.groupAction) k) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, b, e, rfl⟩
  change ((adjointRepresentation R).tprod E.groupAction) k _ ∈
    InducedAlgebraModule.relations (compactInclusion R) (coefficientAction E)
  simp only [map_sub, Representation.tprod_apply, TensorProduct.map_tmul]
  change (R.envelopingAdjoint (k : G) (a * compactInclusion R b)) ⊗ₜ[ℂ] (E.groupAction k e) -
    (R.envelopingAdjoint (k : G) a) ⊗ₜ[ℂ] (E.groupAction k (coefficientAction E b e)) ∈ _
  rw [map_mul, adjoint_inclusion, coefficientAction_adjoint]
  exact Submodule.subset_span
    ⟨R.envelopingAdjoint (k : G) a, compactEnvelopingAdjoint k b, E.groupAction k e, rfl⟩

/-- The diagonal `K`-action descends through the balancing relations. -/
def groupAction : Representation ℂ R.maximalCompact (Space E) :=
  ((adjointRepresentation R).tprod E.groupAction).quotient
    (InducedAlgebraModule.relations (compactInclusion R) (coefficientAction E))
    (relations_le_comap E)

/-- The enveloping algebra acts by left multiplication on the first factor. -/
def envelopingAction : U →ₐ[ℂ] Module.End ℂ (Space E) :=
  InducedAlgebraModule.action (compactInclusion R) (coefficientAction E)

/-- The Lie action is the restriction of the left enveloping action. -/
def lieAction : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (Space E) :=
  (envelopingAction E).toLieHom.comp (ι ℂ)

/-- The class of a pure tensor in the induced space. -/
def tensor (a : U) (e : E.Space) : Space E :=
  InducedAlgebraModule.tensor (compactInclusion R) (coefficientAction E) a e

@[simp]
theorem groupAction_tensor (k : R.maximalCompact) (a : U) (e : E.Space) :
    groupAction E k (tensor E a e) =
      tensor E (R.envelopingAdjoint (k : G) a) (E.groupAction k e) := by
  change (InducedAlgebraModule.relations (compactInclusion R) (coefficientAction E)).mkQ
      (TensorProduct.map (adjointRepresentation R k) (E.groupAction k) (a ⊗ₜ[ℂ] e)) = _
  rw [TensorProduct.map_tmul]
  rfl

@[simp]
theorem envelopingAction_tensor (a x : U) (e : E.Space) :
    envelopingAction E a (tensor E x e) = tensor E (a * x) e :=
  InducedAlgebraModule.action_tensor (compactInclusion R) (coefficientAction E) a x e

theorem lieAction_tensor (X : R.complexLieAlgebra) (a : U) (e : E.Space) :
    lieAction E X (tensor E a e) = tensor E (ι ℂ X * a) e :=
  envelopingAction_tensor E (ι ℂ X) a e

theorem balance (a : U) (Z : R.kAlgebra) (e : E.Space) :
    tensor E (a * ι ℂ (Z : R.complexLieAlgebra)) e = tensor E a (E.lieAction Z e) := by
  have h := InducedAlgebraModule.balance (compactInclusion R) (coefficientAction E) a (ι ℂ Z) e
  rw [show compactInclusion R (ι ℂ Z) = ι ℂ (Z : R.complexLieAlgebra) from
      LieEnvelopingEquiv.map_generator R.kAlgebra.incl Z,
    show coefficientAction E (ι ℂ Z) = E.lieAction Z from lift_ι_apply ℂ E.lieAction Z] at h
  exact h

end Langlands.RealReductive.CompactEnvelopingInduction
