import Langlands.Algebra.FiniteEtaleSplitEmbeddings
import Langlands.BaseChange.Unitary.BlockSimilitudeDiagram
import Langlands.BaseChange.Unitary.UnramifiedPartnerProjection
import Langlands.GroupScheme.RelativeLevi.WeilBlockDiagram

/-! # Splitting Weil restrictions of block similitude diagrams -/

set_option autoImplicit false
noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

instance groupScheme_locallyOfFiniteType {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
    {κ : Type u} [Fintype κ] (b : Module.Basis κ R A) (σ : AlgebraInvolution R A) :
    LocallyOfFiniteType (groupScheme b σ).X.hom := by
  rw [groupScheme_structureMap]
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr inferInstance

end Langlands.Shimura.AlgebraInvolution.SchemeModel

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

set_option maxHeartbeats 1000000 in
/-- The factor diagram for any embedding of the multiplier ring. -/
def embeddingDiagram (ht : ScalarTrace c) (hne : ∃ x : ∀ w, E w, x i ≠ c i (x (bar i)))
    (hf : Function.Injective (algebraMap R (E i))) (hs : Function.Injective (algebraMap A S))
    (he : Algebra.IsFiniteSplit S (S ⊗[A] E i)) (φ : R →ₐ[A] S) :
    BlockPointModel.Diagram Unit n
      (T := (CommGroupScheme.baseChange (q₀ φ)).obj (diagonalGroup c hc b n))
      ((GroupScheme.baseChange (q₀ φ)).map t₀) ((GroupScheme.baseChange (q₀ φ)).map π₀)
      ((GroupScheme.baseChange (q₀ φ)).map δ₀) := by
  letI := φ.toRingHom.toAlgebra
  have h : Nonempty (PartnerProjection (E := fun w => S ⊗[R] E w) (bar := bar)
      (baseChangePartnerConj bar c S)) := by
    obtain ⟨ψ,hψ⟩ := exists_injective_over_of_split hf hs he φ
    obtain ⟨x,hx⟩ := hne
    exact nonempty_of_unramified ht ψ ⟨x, hψ.ne hx⟩
  exact baseChangeDiagram hc b B hB S (Classical.choice h)

local instance diagonal_affine : IsAffine (diagonalGroup c hc b n).toGrp.X.left :=
  inferInstanceAs (IsAffine ((diagonal bar n).group c hc b).X.left)

local instance diagonal_finiteType : LocallyOfFiniteType (diagonalGroup c hc b n).toGrp.X.hom :=
  inferInstanceAs (LocallyOfFiniteType ((diagonal bar n).group c hc b).X.hom)

local notation "F₀" => GroupScheme.baseChange (algebraBaseMap A S)

set_option maxHeartbeats 1600000 in
/-- The common splitting produces compatible factors for all three Weil restrictions. -/
def weilFactors (ht : ScalarTrace c) (hne : ∃ x : ∀ w, E w, x i ≠ c i (x (bar i)))
    (hf : Function.Injective (algebraMap R (E i))) (hs : Function.Injective (algebraMap A S))
    (he : Algebra.IsFiniteSplit S (S ⊗[A] E i)) (hr : Algebra.IsFiniteSplit S (S ⊗[A] R))
    {J : Type} (e : J ≃ (R →ₐ[A] S)) :
    BlockPointModel.Factors J n
      (T := (CommGroupScheme.baseChange (algebraBaseMap A S)).obj
        (AffineWeil.commGroupScheme A R (diagonalGroup c hc b n).toGrp))
      ((F₀).map (AffineWeil.map A R t₀)) ((F₀).map (AffineWeil.map A R π₀))
      ((F₀).map (AffineWeil.map A R δ₀)) := by
  letI := finite_maps_to_domain A R S
  exact AffineWeil.blockFactors A R S (splitEmbeddingEquiv hr).bijective e
    (T := diagonalGroup c hc b n) t₀ π₀ δ₀ (embeddingDiagram hc b B hB ht hne hf hs he)

end Langlands.BaseChange.Unitary.PartnerProjection
