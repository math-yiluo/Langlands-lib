import Langlands.BaseChange.Unitary.WeilSimilitudeDiagram
import Langlands.GroupScheme.RelativeLevi.BlockFactorDescent

/-! # Closed factors for Weil restrictions of block similitude groups -/

set_option autoImplicit false
noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.PartnerProjection

open GroupScheme Langlands.GeneralLinear AdjointPattern Langlands.Algebra.SeparableTensor

variable {W : Type u} [Fintype W] [DecidableEq W] {bar : W → W} {n : ℕ}
  {R : Type u} [CommRing R] {E : W → Type u} [∀ w, CommRing (E w)] [∀ w, Algebra R (E w)]
  {c : ∀ w, E (bar w) →ₐ[R] E w}
  (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)
  {κ : W → Type u} [∀ w, Fintype (κ w)] (b : ∀ w, Module.Basis (κ w) R (E w))
  (B : W → BlockShape n) (hB : ∀ w, B (bar w) = (B w).reverse)
  {A S : Type u} [CommRing A] [CommRing S] [Algebra A R] [Algebra A S]
  [Module.Finite A R] [Module.Free A R] [Algebra.Etale A R]
  [IsDomain S] [Module.Flat A S]
  {i : W} [Algebra A (E i)] [IsScalarTower A R (E i)] [IsDomain (E i)]
  [Algebra.IsIntegral A (E i)] [Algebra.Etale R (E i)]

local notation "π₀" => inclusionHom c hc b (upper_le_blocks B hB)
local notation "t₀" => inclusionHom c hc b (diagonal_le (upper B hB)) ≫ π₀
local notation "δ₀" => diagonalHom B hB c hc b
local notation "q₀" a => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom a))

attribute [local instance] diagonal_affine diagonal_finiteType

local notation "F₀" => GroupScheme.baseChange (algebraBaseMap A S)

set_option maxHeartbeats 1600000 in
/-- The two factor inclusions are pullbacks of nested support inclusions. -/
def closedWeilFactors (ht : ScalarTrace c) (hne : ∃ x : ∀ w, E w, x i ≠ c i (x (bar i)))
    (hf : Function.Injective (algebraMap R (E i))) (hs : Function.Injective (algebraMap A S))
    (he : Algebra.IsFiniteSplit S (S ⊗[A] E i)) (hr : Algebra.IsFiniteSplit S (S ⊗[A] R))
    {J : Type} (e : J ≃ (R →ₐ[A] S)) :
    BlockPointModel.ClosedFactors J n
      (T := (CommGroupScheme.baseChange (algebraBaseMap A S)).obj
        (AffineWeil.commGroupScheme A R (diagonalGroup c hc b n).toGrp))
      ((F₀).map (AffineWeil.map A R t₀)) ((F₀).map (AffineWeil.map A R π₀))
      ((F₀).map (AffineWeil.map A R δ₀)) := by
  refine ⟨weilFactors hc b B hB ht hne hf hs he hr e, ?_, ?_⟩
  · intro a
    exact IsClosedSubgroup.baseChange (q₀ (e a)) (diagonal_composite_closed B hB c hc b)
  · intro a
    exact IsClosedSubgroup.baseChange (q₀ (e a)) (inclusion_closed c hc b (upper_le_blocks B hB))

set_option maxHeartbeats 1600000 in
/-- The descended Borel pair for one Weil restriction, using a finite étale splitting domain. -/
theorem weilBorelPair [Module.Finite A S] [Algebra.Etale A S]
    (ht : ScalarTrace c) (hne : ∃ x : ∀ w, E w, x i ≠ c i (x (bar i)))
    (hf : Function.Injective (algebraMap R (E i))) (hs : Function.Injective (algebraMap A S))
    (he : Algebra.IsFiniteSplit S (S ⊗[A] E i)) (hr : Algebra.IsFiniteSplit S (S ⊗[A] R)) :
    IsBlockBorelPair (T := AffineWeil.commGroupScheme A R (diagonalGroup c hc b n).toGrp)
      (AffineWeil.map A R t₀) (AffineWeil.map A R π₀) := by
  have := finite_maps_to_domain A R S
  have : Etale (algebraBaseMap A S) := (HasRingHomProperty.Spec_iff (P := @Etale)).2
    (RingHom.etale_algebraMap.2 inferInstance)
  have : Surjective (algebraBaseMap A S) :=
    ⟨(RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite A S)).to_isIntegral.comap_surjective hs⟩
  exact BlockPointModel.ClosedFactors.descend (algebraBaseMap A S)
    (closedWeilFactors hc b B hB ht hne hf hs he hr (Finite.equivFin _).symm)

end Langlands.BaseChange.Unitary.PartnerProjection
