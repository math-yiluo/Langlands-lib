import Langlands.Representation.Archimedean.SmoothBanachQuotient
import Langlands.Representation.Archimedean.SmoothClosedInvariantSaturation
import Langlands.Representation.Archimedean.SmoothDerivativeOpenMapping
import Langlands.Representation.Archimedean.SmoothIntertwiner

/-! # Quotients by closed invariant subspaces of the genuine smooth carrier -/

noncomputable section

open Set Topology
open scoped ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.DerivativeSmoothVectors

universe uA uE

section BanachQuotient

variable {G : Type*} [Group G] {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (R : G →* (E →L[ℂ] E)) (U : Submodule ℂ E)
  (hU : ∀ g x, x ∈ U → R g x ∈ U)

private def quotientOperator (g : G) : (E ⧸ U) →L[ℂ] (E ⧸ U) :=
  U.liftQL (U.mkQL.comp (R g)) fun x hx =>
    (Submodule.Quotient.mk_eq_zero U).2 (hU g x hx)

private theorem quotientOperator_mkQL (g : G) (x : E) :
    quotientOperator R U hU g (U.mkQL x) = U.mkQL (R g x) := rfl

/-- The action by bounded operators on the Banach quotient by a closed invariant subspace. -/
def banachQuotientRepresentation : G →* ((E ⧸ U) →L[ℂ] (E ⧸ U)) where
  toFun := quotientOperator R U hU
  map_one' := by
    ext y : 1
    obtain ⟨x, rfl⟩ := U.mkQ_surjective y
    change quotientOperator R U hU 1 (U.mkQL x) = U.mkQL x
    rw [quotientOperator_mkQL, map_one, one_apply_eq_self]
  map_mul' g h := by
    ext y : 1
    obtain ⟨x, rfl⟩ := U.mkQ_surjective y
    change quotientOperator R U hU (g * h) (U.mkQL x) =
      quotientOperator R U hU g (quotientOperator R U hU h (U.mkQL x))
    rw [quotientOperator_mkQL, quotientOperator_mkQL, quotientOperator_mkQL,
      map_mul, mul_apply_eq_comp]

theorem banachQuotientRepresentation_mkQL (g : G) (x : E) :
    banachQuotientRepresentation R U hU g (U.mkQL x) = U.mkQL (R g x) :=
  quotientOperator_mkQL R U hU g x

theorem isContinuousRepresentation_banachQuotient [TopologicalSpace G] [IsClosed (U : Set E)]
    (hR : IsContinuousRepresentation R) :
    IsContinuousRepresentation (banachQuotientRepresentation R U hU) := by
  have hQ : IsOpenQuotientMap (Prod.map (id : G → G) U.mkQL) :=
    IsOpenQuotientMap.id.prodMap U.isOpenQuotientMap_mkQL
  apply hQ.isQuotientMap.continuous_iff.mpr
  exact U.mkQL.continuous.comp hR

end BanachQuotient

section SmoothQuotient

variable {A : Type uA} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A] {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] (R : Aˣ →* (E →L[ℂ] E))

local notation "I" => 𝓘(ℝ, A)
local notation "D" => DerivativeSmoothVectors I R
local notation "ε₀" => derivativeCLM I R []

/-- The Banach subspace obtained by closing the underlying vectors of a smooth subspace. -/
def smoothNormClosure (W : Submodule ℂ D) : Submodule ℂ E :=
  (W.map (ε₀).toLinearMap).topologicalClosure

instance (W : Submodule ℂ D) : IsClosed (smoothNormClosure R W : Set E) :=
  Submodule.isClosed_topologicalClosure _

omit [FiniteDimensional ℝ A] [CompleteSpace E] in
theorem smoothNormClosure_invariant (W : Submodule ℂ D)
    (hWG : ∀ (g : Aˣ) (v : D), v ∈ W → representation I R g v ∈ W) :
    ∀ g x, x ∈ smoothNormClosure R W → R g x ∈ smoothNormClosure R W := by
  intro g x hx
  apply closure_minimal (t := (R g) ⁻¹' (smoothNormClosure R W : Set E)) _
    (IsClosed.preimage (R g).continuous inferInstance) hx
  rintro _ ⟨v, hv, rfl⟩
  apply Submodule.le_topologicalClosure
  exact ⟨representation I R g v, hWG g v hv, rfl⟩

/-- The genuine smooth quotient by a closed invariant subspace is realized by the
Banach quotient by the norm closure of its vectors. The quotient map is equivariant
and open and has precisely the prescribed smooth kernel. -/
def SmoothInvariantQuotientStatement : Prop :=
  have := ‹FiniteDimensional ℝ A›;
  have := ‹CompleteSpace E›;
  IsContinuousRepresentation R →
    ∀ W : Submodule ℂ D, IsClosed (W : Set D) →
      ∀ (hWG : ∀ (g : Aˣ) (v : D), v ∈ W → representation I R g v ∈ W),
        let U := smoothNormClosure R W
        let S := banachQuotientRepresentation R U (smoothNormClosure_invariant R W hWG)
        IsContinuousRepresentation S ∧
        ∃ Q : D →L[ℂ] DerivativeSmoothVectors I S,
          Function.Surjective Q ∧ IsOpenMap Q ∧ Q.toLinearMap.ker = W ∧
          (∀ g v, Q (representation I R g v) = representation I S g (Q v)) ∧
          ∀ v, derivativeCLM I S [] (Q v) = U.mkQL (ε₀ v)

theorem smoothInvariantQuotient : SmoothInvariantQuotientStatement R := by
  intro hR W hW hWG U S
  have hS : IsContinuousRepresentation S :=
    isContinuousRepresentation_banachQuotient R U (smoothNormClosure_invariant R W hWG) hR
  have hg (g : Aˣ) (x : E) : U.mkQL (R g x) = S g (U.mkQL x) :=
    (banachQuotientRepresentation_mkQL R U (smoothNormClosure_invariant R W hWG) g x).symm
  let Q := SmoothIntertwiner.derivativeMap I R S U.mkQL hg
  have hε (v : D) : derivativeCLM I S [] (Q v) = U.mkQL (ε₀ v) :=
    SmoothIntertwiner.derivativeCoordinates_derivativeMapLinear I R S U.mkQL hg v []
  have hinj : Function.Injective (derivativeCLM I S []) :=
    fun _ _ h => (toSmooth I S).injective (Subtype.ext h)
  have hQs : Function.Surjective Q := by
    intro v
    obtain ⟨x, hx, hxv⟩ := smoothBanachQuotient R S U.mkQL hR hS U.mkQ_surjective hg
      (derivativeCLM I S [] v) (toSmooth I S v).prop
    refine ⟨(toSmooth I R).symm ⟨x, hx⟩, hinj ?_⟩
    rw [hε]
    change U.mkQL ((toSmooth I R ((toSmooth I R).symm ⟨x, hx⟩)).val) = _
    rw [LinearEquiv.apply_symm_apply]
    exact hxv
  refine ⟨hS, Q, hQs, isOpenMap_of_surjective_units hR hS Q hQs, ?_, ?_, hε⟩
  · ext v
    rw [LinearMap.mem_ker, ← hinj.eq_iff, map_zero]
    change derivativeCLM I S [] (Q v) = 0 ↔ v ∈ W
    rw [hε]
    change U.mkQ (ε₀ v) = 0 ↔ v ∈ W
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change v ∈ (W.map (ε₀).toLinearMap).topologicalClosure.comap (ε₀).toLinearMap ↔ v ∈ W
    rw [← smoothClosedInvariantSaturation R hR W hW hWG]
  · intro g v
    apply (toSmooth I S).injective
    exact SmoothIntertwiner.map_smoothRepresentation I R S U.mkQL hg g (toSmooth I R v)

end SmoothQuotient

end Langlands.Archimedean.DerivativeSmoothVectors
