import Langlands.Algebra.EnvelopingFilteredTwistedTrace
import Langlands.Algebra.UniversalEnvelopingFilteredMaps

/-! # The finite-dimensional operator for filtered twisted trace reduction -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Algebra.UniversalEnveloping

attribute [local instance 100] LieRing.ofAssociativeRing

variable (k : Type) {L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

local notation "U" => UniversalEnvelopingAlgebra k L
local notation "ι" => UniversalEnvelopingAlgebra.ι k (L := L)
local notation "F[" n "]" => (degreeFiltration k L n)

variable (σ : L →ₗ[k] L) (n : ℕ)

private def twistedTraceBilinear : L →ₗ[k] F[n] →ₗ[k] U :=
  ((LinearMap.mul k U).compl₂ (degreeFiltration k L n).subtype).comp (ι).toLinearMap -
    ((LinearMap.mul k U).flip.compl₂ (degreeFiltration k L n).subtype).comp
      ((ι).toLinearMap.comp σ)

private theorem twistedTraceBilinear_mem (t : L ⊗[k] F[n]) :
    TensorProduct.lift (twistedTraceBilinear k σ n) t ∈ degreeTwistedTraceRelations k σ n := by
  induction t using TensorProduct.inductionOn with
  | tmul x u =>
    exact Submodule.subset_span ⟨x, u, u.property, rfl⟩
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add]
    exact Submodule.add_mem _ h₁ h₂

/-- The tensor presentation of the twisted trace relations in filtration degree `n + 1`. -/
def degreeTwistedTraceTensorMap : L ⊗[k] F[n] →ₗ[k] F[n + 1] :=
  (TensorProduct.lift (twistedTraceBilinear k σ n)).codRestrict _
    (fun t ↦ degreeTwistedTraceRelations_le_degreeFiltration k σ n
      (twistedTraceBilinear_mem k σ n t))

@[simp]
theorem coe_degreeTwistedTraceTensorMap_tmul (x : L) (u : F[n]) :
    (degreeTwistedTraceTensorMap k σ n (x ⊗ₜ[k] u) : U) = ι x * u - u * ι (σ x) := rfl

theorem range_subtype_comp_degreeTwistedTraceTensorMap :
    LinearMap.range ((degreeFiltration k L (n + 1)).subtype.comp
      (degreeTwistedTraceTensorMap k σ n)) = degreeTwistedTraceRelations k σ n := by
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    exact twistedTraceBilinear_mem k σ n t
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, u, hu, rfl⟩
    exact ⟨x ⊗ₜ[k] ⟨u, hu⟩, rfl⟩

variable (M : LieSubalgebra k L)

/-- Enveloping inclusion restricted to a pair of equal degree pieces. -/
def degreeEnvelopingInclusion (d : ℕ) :
    (degreeFiltration k M d) →ₗ[k] F[d] :=
  ((envelopingInclusion k M).toLinearMap.comp (degreeFiltration k M d).subtype).codRestrict _
    (fun u ↦ algHom_mem_degreeFiltration k M L (envelopingInclusion k M)
      (fun x ↦ by
        rw [show envelopingInclusion k M (UniversalEnvelopingAlgebra.ι k x) = ι (x : L) from
          UniversalEnvelopingAlgebra.lift_ι_apply k ((ι).comp M.incl) x]
        exact generator_mem_degreeOne k L x) u.property)

/-- The domain of the twisted trace reduction map in degree `n + 1`. -/
abbrev DegreeTwistedTraceReductionDomain :=
  ↥(degreeFiltration k M (n + 1)) × (L ⊗[k] F[n])

local notation "D" => DegreeTwistedTraceReductionDomain k n M

/-- Add the enveloping representative and the bounded twisted trace relations. -/
def degreeTwistedTraceReductionMap : D →ₗ[k] F[n + 1] :=
  (degreeEnvelopingInclusion k M (n + 1)).coprod (degreeTwistedTraceTensorMap k σ n)

theorem degreeTwistedTraceReductionMap_surjective
    (hspan : ∀ x : L, ∃ m : M, ∃ y : L, x - (m : L) = y - σ y) :
    Function.Surjective (degreeTwistedTraceReductionMap k σ n M) := by
  intro u
  obtain ⟨v, hv, hdiff⟩ := exists_degreeTwistedTraceRepresentative k σ M hspan u.property
  rw [Nat.add_sub_cancel, ← range_subtype_comp_degreeTwistedTraceTensorMap k σ n] at hdiff
  obtain ⟨t, ht⟩ := hdiff
  refine ⟨(⟨v, hv⟩, t), Subtype.ext ?_⟩
  change envelopingInclusion k M v + (degreeTwistedTraceTensorMap k σ n t : U) = u
  change (degreeTwistedTraceTensorMap k σ n t : U) = ↑u - envelopingInclusion k M v at ht
  rw [ht]
  abel

private def degreeTwistedTraceTensorVariation :
    (L →ₗ[k] L) →ₗ[k] (L ⊗[k] F[n] →ₗ[k] F[n + 1]) where
  toFun σ := degreeTwistedTraceTensorMap k σ n - degreeTwistedTraceTensorMap k 0 n
  map_add' σ τ := by
    apply TensorProduct.ext'
    intro x u
    apply Subtype.ext
    simp only [LinearMap.add_apply, LinearMap.sub_apply, Submodule.coe_add, Submodule.coe_sub,
      coe_degreeTwistedTraceTensorMap_tmul, LinearMap.zero_apply, map_zero, mul_zero, sub_zero,
      map_add, mul_add]
    abel
  map_smul' c σ := by
    apply TensorProduct.ext'
    intro x u
    apply Subtype.ext
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Submodule.coe_smul, Submodule.coe_sub,
      coe_degreeTwistedTraceTensorMap_tmul, LinearMap.zero_apply, map_zero, mul_zero, sub_zero,
      map_smul, mul_smul_comm, smul_sub]
    abel

/-- The linear variation of the reduction map from its value at the zero endomorphism. -/
def degreeTwistedTraceReductionVariation : (L →ₗ[k] L) →ₗ[k] (D →ₗ[k] F[n + 1]) :=
  (LinearMap.lcomp k F[n + 1] (LinearMap.snd k (degreeFiltration k M (n + 1)) _)).comp
    (degreeTwistedTraceTensorVariation k (L := L) n)

theorem degreeTwistedTraceReductionMap_eq_add_variation :
    degreeTwistedTraceReductionMap k σ n M =
      degreeTwistedTraceReductionMap k 0 n M + degreeTwistedTraceReductionVariation k n M σ := by
  apply LinearMap.ext
  intro t
  change degreeEnvelopingInclusion k M (n + 1) t.1 + degreeTwistedTraceTensorMap k σ n t.2 =
    (degreeEnvelopingInclusion k M (n + 1) t.1 + degreeTwistedTraceTensorMap k 0 n t.2) +
      (degreeTwistedTraceTensorMap k σ n t.2 - degreeTwistedTraceTensorMap k 0 n t.2)
  abel

end Langlands.Algebra.UniversalEnveloping
