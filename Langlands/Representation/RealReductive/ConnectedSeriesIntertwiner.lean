import Langlands.Representation.Archimedean.FiniteIndexInductionDecomposition
import Langlands.Representation.RealReductive.CompactNormalizerSection
import Langlands.Representation.RealReductive.IdentityComponentDiscreteSeriesConjugation
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesParametrizationReductionProof
import Langlands.Representation.RealReductive.CompactCartanFormulaOrbitProof
import Langlands.Representation.RealReductive.InducedCharacterFullLeviTrace
import Langlands.Representation.RealReductive.CompactCartanRegularCentralizer
import Langlands.Representation.RealReductive.IdentityComponentCompactCartan
import Langlands.Representation.RealReductive.CartanIdentityComponentRoots

/-! # Component intertwiners of connected discrete series -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.Archimedean
open scoped Langlands.RealReductive

namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] connectedComponentNormal

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- The adjoint action carries the Cartan into itself and preserves the form. -/
def FixesCartanParameter (R : RealReductiveGroup A G) (t : LieSubalgebra ℝ R.lieAlgebra)
    (lam : t →ₗ[ℝ] ℂ) (a : G) : Prop :=
  ∀ X : t, ∃ Y : t, R.adjoint a X = (Y : R.lieAlgebra) ∧ lam Y = lam X

set_option maxHeartbeats 700000 in
theorem weylConjugate_of_equivalent_series [ConnectedSpace G]
    {μ ν : Measure R.zeroGroup} {t : LieSubalgebra ℝ R.lieAlgebra}
    {lam eta : t →ₗ[ℝ] ℂ} {π σ : HilbertRepresentation.{v,w} G}
    (hπ : R.IsDiscreteSeriesOfParameter t lam μ π)
    (hσ : R.IsDiscreteSeriesOfParameter t eta ν σ) (he : π.IsEquivalent σ) :
    R.IsWeylConjugate t lam eta := by
  obtain ⟨ht, hl, hr, hμ, _, _, χ, Θ, hΘ, hf⟩ := hπ
  obtain ⟨_, hl', hr', hν, _, _, ψ, Ψ, hΨ, hf'⟩ := hσ
  let := hμ
  let := hν
  have heq := he.eqOn_regularCharacter R.isInnerType_of_connectedSpace
    (R.zeroGroup_eq_top_of_isCompactCartan ht) hμ hΘ (IsRegularCharacterFunction.of_isHaarMeasure (R := R) (μ' := μ) σ hΨ)
  exact (compactCartanFormulaOrbit R t ht lam hl hr eta hl' hr' Θ Ψ hf hf').mp
    (fun _ _ hg => heq hg)

local notation "H" => Subgroup.connectedComponentOfOne G
local notation "D" => R.identityComponent

set_option maxHeartbeats 700000 in
theorem equivalent_inverse_conjNormal_of_intertwiner
    {σ : HilbertRepresentation.{v,w} H} (hi : σ.IsIrreducible) (hu : σ.IsUnitary)
    {g k : G} (hk : (k : G ⧸ H) = (g⁻¹ : G)) (T : σ.Space →L[ℂ] σ.Space)
    (hT : ∀ (h : H) x, T (σ.action h x) = σ.action (MulAut.conjNormal g h) (T x))
    (hne : T ≠ 0) : σ.IsEquivalent (σ.conjNormal k⁻¹) := by
  obtain ⟨e,he⟩ := exists_linearIsometryEquiv_of_nonzero_boundedIntertwiner σ.action
    (σ.conjNormal g).action hu (fun h => hu (MulAut.conjNormal g h)) hi
    (σ.isIrreducible_conjNormal g hi) ⟨T,hT⟩ hne
  let b : H := ⟨k⁻¹ * g⁻¹, QuotientGroup.eq.mp hk⟩
  have hInv (x : H) (v : σ.Space) : σ.action x⁻¹ (σ.action x v) = v := by
    change (σ.action x⁻¹ * σ.action x) v = v
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  let f := ContinuousLinearEquiv.equivOfInverse (σ.action b) (σ.action b⁻¹) (hInv b)
    (fun v => by simpa only [inv_inv] using hInv b⁻¹ v)
  refine ⟨e.toContinuousLinearEquiv.trans f, fun h x => ?_⟩
  change σ.action b (e (σ.action h x)) = σ.action (MulAut.conjNormal k⁻¹ h) (σ.action b (e x))
  rw [he]
  change (σ.action b * σ.action (MulAut.conjNormal g h)) (e x) =
    (σ.action (MulAut.conjNormal k⁻¹ h) * σ.action b) (e x)
  rw [← map_mul, ← map_mul]
  congr 2
  apply Subtype.ext
  simp only [b, Subgroup.coe_mul, MulAut.conjNormal_apply]
  group

set_option maxHeartbeats 800000 in
private theorem exists_compact_correction [ConnectedSpace G]
    {t t' : LieSubalgebra ℝ R.lieAlgebra} (heq : t' = t)
    {lam : t →ₗ[ℝ] ℂ} {eta : t' →ₗ[ℝ] ℂ}
    {μ ν : Measure R.zeroGroup} {π σ : HilbertRepresentation.{v,w} G}
    (hπ : R.IsDiscreteSeriesOfParameter t lam μ π)
    (hσ : R.IsDiscreteSeriesOfParameter t' eta ν σ) (he : π.IsEquivalent σ) :
    ∃ n ∈ R.maximalCompact, ∀ X : t', ∃ Y : t,
      R.adjoint n X = (Y : R.lieAlgebra) ∧ lam Y = eta X := by
  subst t'
  obtain ⟨n,hn,hn',rfl⟩ := weylConjugate_of_equivalent_series hπ hσ he
  exact ⟨n⁻¹, R.maximalCompact.inv_mem (R.mem_maximalCompact_of_compactCartan_normalizer hπ.1 hn),
    fun X => ⟨⟨_,hn' X X.property⟩,rfl,rfl⟩⟩

variable {t : LieSubalgebra ℝ R.lieAlgebra}
local notation "t₁" => R.identityComponentCartanSubalgebra t
local notation "E" => R.lieEquivToIdentityComponent
local notation "F" => R.identityComponentCartanEquiv t

private theorem conj_identityComponentCartan_eq {k : G} (hk : R.conjSubalgebra k t = t) :
    R.identityComponentConjCartan k t₁ = t₁ := by
  have h (X : R.lieAlgebra) : R.identityComponentAdjoint k (E X) = E (R.adjoint k X) := by
    change E (R.adjoint k ((E).symm (E X))) = _
    rw [LieEquiv.symm_apply_apply]
  apply le_antisymm
  · rintro _ ⟨_,⟨X,hX,rfl⟩,rfl⟩
    refine ⟨R.adjoint k X, ?_, (h X).symm⟩
    rw [← hk]
    exact ⟨X,hX,rfl⟩
  · rintro _ ⟨X,hX,rfl⟩
    rw [← hk] at hX
    obtain ⟨Y,hY,rfl⟩ := hX
    exact ⟨E Y,⟨Y,hY,rfl⟩,h Y⟩

variable {lam : t →ₗ[ℝ] ℂ}
local notation "λ₁" => R.identityComponentCartanFormEquiv t lam

set_option maxHeartbeats 1400000 in
theorem exists_fixesCartanParameter_of_equivalent_conjNormal
    {σ : HilbertRepresentation.{v,w} H} {μ : Measure (D).zeroGroup}
    (h₀ : (D).zeroGroup = ⊤) (hσ : (D).IsDiscreteSeriesOfParameter t₁ λ₁ μ σ)
    (k : R.maximalCompact) (hk : R.conjSubalgebra k t = t)
    (he : σ.IsEquivalent (σ.conjNormal (k : G)⁻¹)) :
    ∃ n : H, (n : G) ∈ R.maximalCompact ∧ R.FixesCartanParameter t lam (n.val * k.val) := by
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hτ := R.isDiscreteSeriesOfParameter_identityComponentConj k t₁ h₀ hσ
  obtain ⟨n,hn,h⟩ := exists_compact_correction (conj_identityComponentCartan_eq hk) hσ hτ he
  rw [(compactCartanIdentityComponent R).2.2.2.2] at hn
  refine ⟨n,hn,fun X => ?_⟩
  obtain ⟨Y,hY,hf⟩ := h (R.identityComponentCartanConjEquiv k t₁ (F X))
  refine ⟨(F).symm Y, ?_, ?_⟩
  · have hy := congrArg R.identityComponentLieAlgEquiv hY
    rw [R.identityComponentLieAlgEquiv_adjoint, R.coe_identityComponentCartanConjEquiv] at hy
    rw [map_mul, LinearEquiv.mul_apply]
    exact hy
  · rw [R.identityComponentCartanConjForms_apply, R.identityComponentCartanFormEquiv_apply,
      R.identityComponentCartanFormEquiv_apply, LieEquiv.symm_apply_apply] at hf
    exact hf

set_option maxHeartbeats 1200000 in
/-- If all compact stabilizers of the parameter lie in `U`, conjugates by
points outside `U` admit only the zero bounded intertwiner. -/
theorem intertwiner_eq_zero_of_fixesCartanParameter_mem
    {σ : HilbertRepresentation.{v,w} H} {μ : Measure (D).zeroGroup}
    (ht : R.IsCompactCartan t) (h₀ : (D).zeroGroup = ⊤)
    (hσ : (D).IsDiscreteSeriesOfParameter t₁ λ₁ μ σ)
    {U : Subgroup G} (hU : H ≤ U)
    (hfix : ∀ a ∈ R.maximalCompact, R.FixesCartanParameter t lam a → a ∈ U)
    (g : G) (hg : g ∉ U) (T : σ.Space →L[ℂ] σ.Space)
    (hT : ∀ (h : H) (x : σ.Space), T (σ.action h x) = σ.action (MulAut.conjNormal g h) (T x)) :
    T = 0 := by
  by_contra hne
  obtain ⟨k,hk,hK,htk⟩ := exists_compactNormalizerRep ht (le_refl H) (g⁻¹ : G)
  have hu : σ.IsUnitary := fun h => hσ.2.2.2.2.2.1.1 ⟨h, by rw [h₀]; trivial⟩
  have he := equivalent_inverse_conjNormal_of_intertwiner hσ.2.2.2.2.1 hu hk T hT hne
  obtain ⟨n,hn,h⟩ := exists_fixesCartanParameter_of_equivalent_conjNormal h₀ hσ ⟨k,hK⟩ htk he
  have hnk := hfix _ (R.maximalCompact.mul_mem hn hK) h
  have hku := U.mul_mem (U.inv_mem (hU n.property)) hnk
  rw [inv_mul_cancel_left] at hku
  have hgu := U.mul_mem hku (hU (QuotientGroup.eq.mp hk))
  rw [mul_inv_cancel_left] at hgu
  exact hg (U.inv_mem_iff.mp hgu)

end Langlands.RealReductive.RealReductiveGroup
