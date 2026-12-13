import Langlands.BaseChange.Unitary.SimilitudeSupportedObstruction
import Langlands.BaseChange.Unitary.SimilitudeTwistedGramLocalization

/-! # Killing a supported norm class by extension of the coefficient algebra -/

noncomputable section

open NumberField Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.AdelicFunctoriality Langlands.GroupScheme.TensorGaloisPoint
open scoped TensorProduct NumberField

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000

section Family

variable {k A I : Type} [Field k] [CommRing A] [Algebra k A] {F : I → Type}
  [∀ i, CommRing (F i)] [∀ i, Algebra k (F i)] {f : ∀ i, A →ₐ[k] F i}
  {K P : Type} [Field K] [Field P] [Algebra k K] [Algebra K P] [FiniteDimensional K P]

theorem HasSingleComponents.tensorMap (h : HasSingleComponents f) (L : Type) [Field L]
    [Algebra k L] : HasSingleComponents (F := fun i => L ⊗[k] F i)
      (fun i => Langlands.GroupScheme.TensorGaloisPoint.tensorMap k L (f i)) where
  ext := (h.tensor L).ext
  single := (h.tensor L).single

/-- A unit supported in one component comes from the resolution if it does there. -/
theorem HasSingleComponents.mem_resolution (h : HasSingleComponents f) (i : I)
    (x : (FixedAlgebra k K A)ˣ) (hx : ∀ j, j ≠ i → fixedUnitMap K (f j) x = 1)
    (hi : fixedUnitMap K (f i) x ∈ (resolution k K P (F i)).range) :
    x ∈ (resolution k K P A).range := by
  obtain ⟨⟨a, b⟩, hab⟩ := hi
  obtain ⟨c, hc, hc'⟩ := ((h.tensor K).tensor P).unit i a
  obtain ⟨d, hd, hd'⟩ := h.unit i b
  refine ⟨(c, d), Units.ext ((h.tensor K).ext fun j => ?_)⟩
  suffices he : fixedUnitMap K (f j) (resolution k K P A (c, d)) = fixedUnitMap K (f j) x from
    congrArg Units.val he
  rw [fixedUnitMap, ← resolution_map]
  by_cases hj : j = i
  · subst j
    have he : ambientMap (f i) (c, d) = (a, b) := Prod.ext hc hd
    rw [he]
    exact hab
  · have he : ambientMap (f j) (c, d) = 1 := Prod.ext (hc' j hj) (hd' j hj)
    rw [he, map_one, hx j hj]

end Family

variable {k K P L : Type} [Field k] [NumberField k] [Field K] [NumberField K]
  [Field P] [NumberField P] [Algebra k K] [Algebra K P] [FiniteDimensional K P]
  [Field L] [Algebra k L]

local notation "ea" => normQuotientEquivAdelic k K P
local notation "ι" => cyclicInclusion k L (Adeles k)
local notation "F[" v "]" => L ⊗[k] (placeCompletion k v)

theorem supported_extension_eq_one {v : Langlands.Global.FinitePlace k} {u : Ideles K}
    (h : IsSimilitudeIdeleAt k K v u)
    (hs : Function.Surjective (resolution k K P F[.inr v])) :
    normQuotientMap ι ((ea).symm (QuotientGroup.mk u)) = 1 := by
  let z := Units.map (numberFieldAdeleTensorEquiv k K).symm.toMonoidHom u
  have hu : (ea).symm (QuotientGroup.mk u) = QuotientGroup.mk z := by
    apply (ea).injective
    rw [MulEquiv.apply_symm_apply]
    exact congrArg QuotientGroup.mk (Units.ext ((numberFieldAdeleTensorEquiv k K).apply_symm_apply u.val).symm)
  rw [hu]
  change (QuotientGroup.mk (fixedUnitMap K ι z) : NormQuotient k K P _) = 1
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ((adeleProjection_hasSingleComponents k).tensorMap L).mem_resolution (.inr v) _ ?_ (hs _)
  intro j hj
  have hz : fixedUnitMap K (adeleProjection k j) z = 1 := Units.ext (tensor_eq_one_away h j hj)
  rw [fixedUnitMap_cyclicInclusion, hz, map_one]

section Split

variable {k' K' M P' R : Type} [Field k'] [Field K'] [Field M] [Field P']
  [Algebra k' K'] [Algebra k' M] [Algebra k' P'] [Algebra M P'] [Algebra K' P']
  [IsScalarTower k' K' P'] [IsScalarTower k' M P'] [Algebra.IsPushout k' M K' P']
  [FiniteDimensional k' M] [IsGalois k' M] [FiniteDimensional K' P']
  [CommRing R] [Algebra k' R]

/-- An embedding into the coefficient ring already splits the pushed-out norm. -/
theorem resolution_surjective_of_embedding (e : M →ₐ[k'] R) :
    Function.Surjective (resolution k' K' P' R) := by
  let f : M →ₐ[k'] FixedAlgebra k' K' R := Algebra.TensorProduct.includeRight.comp e
  let : Algebra M (FixedAlgebra k' K' R) := f.toRingHom.toAlgebra
  let : IsScalarTower k' M (FixedAlgebra k' K' R) := IsScalarTower.of_algHom f
  intro x
  obtain ⟨y, hy⟩ := Langlands.Algebra.pushoutTensorNormSurjective k' K' M P' M
    (FixedAlgebra k' K' R) (Normal.splits inferInstance) ⟨AlgHom.id _ _⟩ x
  refine ⟨(y, 1), ?_⟩
  rw [resolution_apply, hy, map_one, div_one]

end Split

end Langlands.BaseChange.Unitary.SimilitudeTorus
