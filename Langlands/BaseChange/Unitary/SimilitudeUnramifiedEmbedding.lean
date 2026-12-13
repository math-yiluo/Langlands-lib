import Langlands.BaseChange.Unitary.SimilitudeGlobalDatum
import Langlands.BaseChange.CompletionRelativeFieldInvariants
import Langlands.ClassFieldTheory.Local.UnramifiedNormMembershipProof
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.Global.AdelicFunctoriality.CompletedTensorComparisonProof
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.OrderReversal

/-! # Embeddings at a common unramified place -/

noncomputable section

namespace Langlands.BaseChange.Unitary

open NumberField Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Global.CompletionPadic
open scoped NumberField FiniteExtension TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {k M L : Type} [Field k] [NumberField k] [Field M] [NumberField M]
  [Field L] [NumberField L] [Algebra k M] [Algebra k L]
  {v : Langlands.Global.FinitePlace k}

open FiniteExtension in
private theorem norm_mem_iff_dvd_ord (q : Langlands.Global.FinitePlace M)
    [q.asIdeal.LiesOver v.asIdeal] (hu : Algebra.IsUnramifiedAt (𝓞 k) q.asIdeal)
    (x : (FiniteCompletion k v)ˣ) :
    x ∈ LocalFieldTheory.localNormSubgroup (FiniteCompletion k v) (FiniteCompletion M q) ↔
      (Module.finrank (FiniteCompletion k v) (FiniteCompletion M q) : ℤ) ∣
        (topologicalData v).ord x.val := by
  let : Algebra (Padic (residuePrime v)) (padicField v).Carrier := padicAlgebra v
  let : Algebra (Padic (residuePrime v)) (FiniteExtension.towerPadicField v q).Carrier :=
    towerPadicAlgebra v q
  have : IsScalarTower (Padic (residuePrime v)) (padicField v).Carrier
      (FiniteExtension.towerPadicField v q).Carrier := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (padicField v).Carrier (FiniteExtension.towerPadicField v q).Carrier :=
    local_finite v q
  exact LocalClassField.unramifiedNormMembership (residuePrime v) (padicField v)
    (FiniteExtension.towerPadicField v q) (topologicalData v) (towerTopologicalData v q)
    (ramificationIndex_eq_of_ramificationIdx_eq_one v q (q.asIdeal.ramificationIdx_eq_one _)) x

/-- For unramified cyclic completions, divisibility of degrees gives a field embedding. -/
theorem nonempty_completion_embedding_of_unramified
    [IsGalois k M] [IsCyclic (M ≃ₐ[k] M)] [IsGalois k L] [IsCyclic (L ≃ₐ[k] L)]
    (q : Langlands.Global.FinitePlace M) (w : Langlands.Global.FinitePlace L)
    [q.asIdeal.LiesOver v.asIdeal] [w.asIdeal.LiesOver v.asIdeal]
    (hq : Algebra.IsUnramifiedAt (𝓞 k) q.asIdeal) (hw : Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    (hd : Module.finrank (FiniteCompletion k v) (FiniteCompletion M q) ∣
      Module.finrank (FiniteCompletion k v) (FiniteCompletion L w)) :
    Nonempty (FiniteCompletion M q →ₐ[FiniteCompletion k v] FiniteCompletion L w) := by
  let := completion_isAbelianGalois v q
  let := completion_isAbelianGalois v w
  let := FiniteExtension.local_finite v q
  let := FiniteExtension.local_finite v w
  let := (topologicalData v).valuativeRel
  let := (topologicalData v).topology
  let := (topologicalData v).localField
  apply LocalClassFieldTheory.nonempty_algHom_of_normSubgroup_le
  intro x hx
  rw [norm_mem_iff_dvd_ord q hq]
  exact dvd_trans (Int.natCast_dvd_natCast.mpr hd) ((norm_mem_iff_dvd_ord w hw x).mp hx)

/-- The embedding may be viewed on the whole tensor product when there is a single upper place. -/
theorem IsUnramifiedFieldAt.nonempty_tensor_embedding
    [IsGalois k M] [IsCyclic (M ≃ₐ[k] M)] [IsGalois k L] [IsCyclic (L ≃ₐ[k] L)]
    {m l : ℕ} (hm : IsUnramifiedFieldAt k M v m) (hl : IsUnramifiedFieldAt k L v l)
    (hd : m ∣ l) : Nonempty (M →ₐ[k] L ⊗[k] (FiniteCompletion k v)) := by
  obtain ⟨q, _, hq, hqm⟩ := hm
  obtain ⟨w, hw', hw, hwl⟩ := hl
  let e := AlgEquiv.ofBijective (finiteTensorMap (L := L) v) ((completedTensorComparison k L).1 v)
  let f (z : FinitePlacesAbove L v) : M →ₐ[k] FiniteCompletion L z.val := by
    obtain rfl : z = w := hw' z
    have hj := nonempty_completion_embedding_of_unramified (v := v) q.val z.val hq hw
      (by rw [hqm, hwl]; exact hd)
    exact (hj.some.restrictScalars k).comp (Algebra.algHom k M (FiniteCompletion M q.val))
  exact ⟨(Algebra.TensorProduct.comm k (FiniteCompletion k v) L).toAlgHom.comp
    ((e.symm.toAlgHom.restrictScalars k).comp (AlgHom.pi f))⟩

end Langlands.BaseChange.Unitary
