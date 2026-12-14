import Langlands.BaseChange.Unitary.SimilitudeIntegralLevel

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency.types false

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Shimura
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.FiniteUnitary
open Langlands.Shimura.AlgebraInvolution.SchemeModel
open scoped WithZero NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.BaseChange.Unitary

open Module Filter AlgebraInvolution
namespace IntegralBasis

variable {k L B M ι κ : Type} [Field k] [NumberField k] [Field L] [NumberField L]
  [Algebra k L] (a : Basis ι k L) [Ring B] [Algebra k B] [Field M] [Algebra k M]
  (v : Langlands.Global.FinitePlace k)

local notation "F" => FiniteCompletion k v
local notation "T" => (F ⊗[k] L)
local notation "Z" => (F ⊗[k] M)
local notation "O" => (adicCompletionIntegers k v).toSubring

/-- The basis lattice is the set of elements with compact powers at almost every place. -/
theorem eventually_compactPowers [Fintype ι] :
    ∀ᶠ u : Langlands.Global.FinitePlace k in cofinite,
      letI := moduleTopology (FiniteCompletion k u) (FiniteCompletion k u ⊗[k] L)
      ∀ x : FiniteCompletion k u ⊗[k] L, HasIntegralCoordinates a u x ↔ HasCompactPowers x := by
  filter_upwards [eventually_finiteTensorMap_iff a] with v hv
  let := moduleTopology (FiniteCompletion k v) (FiniteCompletion k v ⊗[k] L)
  let W := FinitePlacesAbove L v
  let S := fun w : W => w.1.adicCompletion L
  let e := AlgEquiv.ofBijective (finiteTensorMap v) ((completedTensorComparison k L).1 v)
  let : ∀ w : W, IsModuleTopology (FiniteCompletion k v) (S w) :=
    fun w => by
      let : NontriviallyNormedField (FiniteCompletion k v) :=
        Valued.toNontriviallyNormedField (FiniteCompletion k v) (WithZero (Multiplicative ℤ))
      exact isModuleTopologyOfFiniteDimensional
  have := IsModuleTopology.toContinuousAdd (FiniteCompletion k v) (FiniteCompletion k v ⊗[k] L)
  have hf : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hg : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  intro x
  rw [hv]
  have he : HasCompactPowers (e x) ↔ HasCompactPowers x := by
    refine ⟨fun h => ?_, fun h => h.map e.toMonoidHom hf⟩
    have h' : HasCompactPowers (e.symm (e x)) := h.map e.symm.toMonoidHom hg
    rwa [AlgEquiv.symm_apply_apply] at h'
  rw [← he, HasCompactPowers.pi_iff]
  exact forall_congr' fun w => (compactPowers_completion w.1 _).symm

omit [NumberField L] in
/-- Project to one extension coordinate in an iterated tensor product. -/
def slice (N : Type) [AddCommGroup N] [Module (F) N] (i : ι) :
    T ⊗[F] N →ₗ[F] N :=
  (TensorProduct.lid (F) N).toLinearMap.comp (((a.baseChange (F)).coord i).rTensor N)

omit [NumberField L] in
@[simp] theorem slice_tmul {N : Type} [AddCommGroup N] [Module (F) N] (i : ι) (s : T) (x : N) :
    slice a v N i (s ⊗ₜ[F] x) = (a.baseChange (F)).repr s i • x := by
  simp [slice]

omit [NumberField L] in
theorem slice_repr (b : Basis κ k B) (x : T ⊗[k] B) (i : ι) (j : κ) :
    (b.baseChange (F)).repr
      (slice a v _ i (baseChangeTowerEquiv k (F) (T) B x)) j =
    (a.baseChange (F)).repr ((b.baseChange (T)).repr x j) i := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul s b' =>
    rw [baseChangeTowerEquiv_tmul, slice_tmul, map_smul, Finsupp.smul_apply,
      Basis.baseChange_repr_tmul, Basis.baseChange_repr_tmul,
      ← IsScalarTower.algebraMap_smul (F) _ s, map_smul, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, Algebra.smul_def, mul_one, mul_comm]

omit [NumberField L] in
/-- Reassociate the two coefficient extensions before completing. -/
def combine : T ⊗[F] Z ≃ₐ[F] F ⊗[k] (L ⊗[k] M) :=
  (((baseChangeTowerEquiv k (F) (T) M).symm).restrictScalars (F)).trans
    (Algebra.TensorProduct.assoc k k (F) (F) L M)

omit [NumberField L] in
theorem combine_repr (b : Basis κ k M) (x : T ⊗[F] Z) (i : ι) (j : κ) :
    ((a.tensorProduct b).baseChange (F)).repr (combine v x) (i, j) =
    (b.baseChange (F)).repr (slice a v _ i x) j := by
  obtain ⟨y, rfl⟩ := (baseChangeTowerEquiv k (F) (T) M).surjective x
  rw [slice_repr]
  simp only [combine, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
    AlgEquiv.symm_apply_apply]
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul s m =>
    induction s using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, Finsupp.add_apply, hx, hy]
    | tmul t l =>
      rw [Algebra.TensorProduct.assoc_tmul, Basis.baseChange_repr_tmul,
        Basis.tensorProduct_repr_tmul_apply, Basis.baseChange_repr_tmul,
        ← IsScalarTower.algebraMap_smul (F) _ (t ⊗ₜ[k] l), map_smul,
        Finsupp.smul_apply, Basis.baseChange_repr_tmul, smul_eq_mul, mul_smul,
        IsScalarTower.algebraMap_smul]

local instance coefficientTopology : TopologicalSpace (T ⊗[F] Z) :=
  moduleTopology (F) (T ⊗[F] Z)

omit [NumberField L] in
/-- The basis of the cyclic extension tests integrality over the completed centre,
component by component. -/
theorem eventually_slices [Fintype ι] [NumberField M] [Fintype κ]
    (b : Basis κ k M) (h : IsField (L ⊗[k] M)) :
    ∀ᶠ u : Langlands.Global.FinitePlace k in cofinite,
      ∀ x : (FiniteCompletion k u ⊗[k] L) ⊗[FiniteCompletion k u] (FiniteCompletion k u ⊗[k] M),
        HasCompactPowers x ↔ ∀ (i : ι) (w : FinitePlacesAbove M u),
          finiteTensorMap u (slice a u _ i x) w ∈ w.1.adicCompletionIntegers M := by
  let : Field (L ⊗[k] M) := h.toField
  let : FiniteDimensional k (L ⊗[k] M) := Module.Finite.of_basis (a.tensorProduct b)
  let : NumberField (L ⊗[k] M) := NumberField.of_module_finite k _
  filter_upwards [eventually_compactPowers (a.tensorProduct b), eventually_finiteTensorMap_iff b]
    with u hu hb
  let K := FiniteCompletion k u
  let N := (K ⊗[k] L) ⊗[K] (K ⊗[k] M)
  let P := K ⊗[k] (L ⊗[k] M)
  let := moduleTopology K P
  have := IsModuleTopology.toContinuousAdd K P
  have := IsModuleTopology.toContinuousAdd K N
  let e : N ≃ₐ[K] P := combine u
  have hf : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hg : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  intro x
  have he : HasCompactPowers x ↔ HasCompactPowers (e x) := by
    refine ⟨fun h => h.map e.toMonoidHom hf, fun h => ?_⟩
    have h' : HasCompactPowers (e.symm (e x)) := h.map e.symm.toMonoidHom hg
    rwa [AlgEquiv.symm_apply_apply] at h'
  refine he.trans ((hu (e x)).symm.trans ?_)
  simp only [← hb, HasIntegralCoordinates, Prod.forall, e]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  erw [combine_repr a u b x i j]

end IntegralBasis
end Langlands.BaseChange.Unitary
