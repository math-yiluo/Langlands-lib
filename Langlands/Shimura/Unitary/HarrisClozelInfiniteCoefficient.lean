import Langlands.Shimura.Unitary.HarrisClozelDetectedDescent
import Langlands.TraceFormula.L2Factorization.InfiniteClauses
import Langlands.TraceFormula.L2Factorization.TraceTransfer
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.Hecke Langlands.Automorphic
open FiniteAlgebraUnits.PlaceChart Langlands.Unramified Langlands.Correspondence
open scoped Classical CategoryTheory.MonObj

open Langlands.Analysis Langlands.ClassFieldTheory.Global
open scoped NumberField
open CategoryTheory AlgebraicGeometry Langlands.TraceFormula Langlands.Analysis.OperatorIdeals
open Langlands.Global.RestrictionSplitCentre Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.Unramified.WeakInduction
namespace Langlands.Shimura.HarrisClozel
section Tests
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [∀ v : Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
  (hG : IsConnectedReductive G)
  (U : ∀ v : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
  (μp : ∀ v : Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
  [∀ v, (μp v).IsHaarMeasure] (μinf : Measure (InfiniteAdelicGroupPoints F G))
  (S : Finset (Global.FinitePlace F))

local notation "C[" w "]" => HeckeAlgebra.Corner (μp w) (U w) (hU w)
variable {hG U hU μp μinf S} {D : TraceSpectrum hG U hU μp μinf S}
  (X : SpectrumTest D)
namespace SpectrumTest
variable (i : D.parts) [CompleteSpace i.val]

/-- The integrated infinite factor on the archimedean component of one summand. -/
def infiniteOperator : (D.factor i).H →L[ℂ] (D.factor i).H :=
  integratedIsometricAction μinf (D.factor i).σ (D.factor i).norm_σ (D.factor i).measurable_σ
    X.inf X.int_inf

/-- For the identity twist a nonzero coefficient forces a nonzero infinite trace
as soon as both integrated operators are trace class. -/
theorem infiniteTrace_ne_zero (he : X.twist = ContinuousLinearMap.id ℂ _)
    (ht : X.TraceClass) (hi : X.coeff i ≠ 0) (hc : IsTraceClass (X.infiniteOperator i)) :
    operatorTrace (X.infiniteOperator i) ≠ 0 := by
  unfold TraceClass at ht
  unfold coeff TraceSpectrum.weight compressionWeight at hi
  rw [he] at ht hi
  have hd : ∀ p ∉ S, D.fixedDim i p = 0 ∨ D.fixedDim i p = 1 := by
    intro p hp
    have := X.dim i ⟨p, hp⟩
    change D.fixedDim i p ≤ 1 at this
    omega
  have h := (D.factor i).operatorTrace_compression_heckeTests S S (Finset.Subset.refl _)
    D.vol hd (fun _ => 1) X.inf X.int_inf hc X.fin (fun _ hp hn => (hn hp).elim)
    _ (fun _ => rfl) X.int (isTraceClass_compression i.val _ ht)
  intro hz
  unfold infiniteOperator at hz
  apply hi
  refine h.trans ?_
  split <;> simp [hz]

open Langlands.Archimedean Langlands.TraceFormula.L2Factorization
open Langlands.TraceFormula.IsotypicTrace
local notation "LL" => Lp ℂ 2 (canonicalMeasure F G)
local notation "σ" => (D.factor i).σ
local notation "HH" => (D.factor i).H
local notation "π" => αinf F G hG
local notation "A" => canonicalIntegratedAction F G hG (L2Factorization.restrictedTest F G U X.inf X.fin S) X.int

private theorem exists_intertwiner_aux {M N V W : Type} [Group M] [Group N]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Nontrivial V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (ρ : M →* (V →L[ℂ] V)) (τ : N →* (W →L[ℂ] W)) (inc : M →* N)
    (hs : ∀ a, ∃ y c, a = inc y * c ∧ ∀ y', inc y' * c = c * inc y')
    (P : Submodule ℂ W) [CompleteSpace P] (hp : ∀ g, ∀ x ∈ P, τ g x ∈ P)
    (hirr : ∀ Q : Submodule ℂ P, IsClosed (Q : Set P) →
      (∀ a, ∀ x ∈ Q, restrictAction τ P hp a x ∈ Q) → Q = ⊥ ∨ Q = ⊤)
    (j : V →ₗᵢ[ℂ] W) (hj : ∀ x, j x ∈ P) (hj' : ∀ g x, j (ρ g x) = τ (inc g) (j x))
    (T : W →L[ℂ] W) (hi : operatorTrace (summandCompression P T) ≠ 0) :
    ∃ J : V →L[ℂ] W, (∀ g x, J (ρ g x) = τ (inc g) (J x)) ∧ T ∘L J ≠ 0 := by
  let β := restrictAction τ P hp
  let I : boundedIntertwiners ρ (β.comp inc) := ⟨j.toContinuousLinearMap.codRestrict P hj,
    fun g x => Subtype.ext (hj' g x)⟩
  have hI : I.val ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    intro h
    apply hx
    apply j.injective
    rw [map_zero]
    exact congrArg (fun L : V →L[ℂ] P => (L x : W)) h
  have hspan := RestrictedTensor.span_boundedIntertwiners_eq_top β inc ρ hs hirr I hI
  by_contra! h
  let B := T ∘L P.subtypeL
  have hk : (⊤ : Submodule ℂ P) ≤ LinearMap.ker B.toLinearMap := by
    rw [← hspan]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) B.isClosed_ker
    rintro _ ⟨L, x, rfl⟩
    exact DFunLike.congr_fun (h (P.subtypeL ∘L L.val) (fun g y =>
      congrArg Subtype.val (L.property g y))) x
  apply hi
  have hz : summandCompression P T = 0 := by
    refine ContinuousLinearMap.ext fun x => ?_
    change P.orthogonalProjectionOnto (B x) = 0
    rw [show B x = 0 from hk (show x ∈ (⊤ : Submodule ℂ P) from Submodule.mem_top), map_zero]
  rw [hz, operatorTrace_zero]

private theorem exists_intertwiner_not_killed (he : X.twist = ContinuousLinearMap.id ℂ _)
    (hi : X.coeff i ≠ 0) :
    ∃ J : HH →L[ℂ] LL, (∀ g x, J (σ g x) = π g (J x)) ∧ A ∘L J ≠ 0 := by
  have hP := D.irr i
  have : Nontrivial HH := (D.factor i).irreducible_σ.1
  have hocc : ∃ j : HH →ₗᵢ[ℂ] LL, (∀ x, j x ∈ i.val) ∧ ∀ g x, j (σ g x) = π g (j x) :=
    (D.factor i).embedding_σ
  obtain ⟨j, hj, hj'⟩ := hocc
  unfold coeff TraceSpectrum.weight compressionWeight at hi
  rw [he] at hi
  have h := exists_intertwiner_aux σ (Rb F G hG) (ofInfinite F G).toMonoidHom
    RestrictedTensor.exists_ofInfinite_split i.val hP.2.2.1
    (restrictAction_irreducible (Rb F G hG) i.val hP.2.2.1 hP.2.2.2) j hj hj' A hi
  exact h

private theorem traceClass_of_intertwiner {M V W : Type} [Group M]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (ρ : M →* (V →L[ℂ] V)) (τ : M →* (W →L[ℂ] W))
    (hu : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y)
    (hv : ∀ g x y, inner ℂ (τ g x) (τ g y) = inner ℂ x y)
    (hi : IsTopologicallyIrreducible ρ) (B : W →L[ℂ] W) (T : V →L[ℂ] V) (ht : IsTraceClass B)
    (J K : V →L[ℂ] W) (hK : ∀ g x, K (ρ g x) = τ g (K x))
    (hne : B ∘L J ≠ 0) (he : B ∘L J = K ∘L T) : IsTraceClass T := by
  have hadj := adjoint_mem_boundedIntertwiners ρ τ hu hv ⟨K, hK⟩
  obtain ⟨c, hc⟩ := exists_eq_scalar_of_unitary_commute ρ hu hi
    (K.adjoint ∘L K) fun g => ContinuousLinearMap.ext fun x => by
      change K.adjoint (K (ρ g x)) = ρ g (K.adjoint (K x))
      rw [hK g x]
      exact hadj g (K x)
  have hc' : c ≠ 0 := by
    intro h
    rw [h, zero_smul] at hc
    apply hne
    rw [he]
    have hk : K = 0 := by
      refine ContinuousLinearMap.ext fun x => (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
      rw [← ContinuousLinearMap.adjoint_inner_right]
      change inner ℂ x ((K.adjoint ∘L K) x) = 0
      rw [hc, zero_apply, inner_zero_right]
    rw [hk, ContinuousLinearMap.zero_comp]
  have h := (traceClassIdeal.{0, 0} W V).2.2.2.2 _ K.adjoint J ht
  rw [ContinuousLinearMap.comp_assoc, he, ← ContinuousLinearMap.comp_assoc, hc,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp] at h
  have h' := isTraceClass_smul c⁻¹ _ h
  rwa [smul_smul, inv_mul_cancel₀ hc', one_smul] at h'

variable [μinf.IsHaarMeasure]

set_option maxHeartbeats 6000000 in
omit [CompleteSpace i.val] in
private theorem exists_intertwiner_split (J : HH →L[ℂ] LL)
    (hJ : ∀ g x, J (σ g x) = π g (J x)) :
    ∃ K : HH →L[ℂ] LL, (∀ g x, K (σ g x) = π g (K x)) ∧ A ∘L J = K ∘L X.infiniteOperator i := by
  classical
  have := (D.irr i).2.1.completeSpace_coe
  have splitTest := exists_restrictedTest_split U hG hU D.integral D.eventual μp μinf S D.vol
  let c := splitTest.choose
  have hsplit := splitTest.choose_spec.2 S (Finset.Subset.refl S) X.inf X.int_inf X.fin X.int
  let P := tailFixed F G hG U S
  let B : HH →L[ℂ] LL := ((c : ℂ) • P.starProjection) ∘L J
  have hB (g) (x) : B (σ g x) = π g (B x) := by
    change (c : ℂ) • P.starProjection (J (σ g x)) = π g ((c : ℂ) • P.starProjection (J x))
    rw [hJ g x, map_smul]
    exact congrArg ((c : ℂ) • ·) (starProjection_commute π (fun g x y => inner_Rb F G hG _ x y)
      P g (tailFixed_invariant_inf F G hG U S g) (tailFixed_invariant_inf F G hG U S g⁻¹) (J x))
  let Z : Global.FinitePlace F → (LL →L[ℂ] LL) := fun q =>
    integratedIsometricAction (μp q) (αq F G hG q) (fun _ y => norm_Rb F G hG _ y)
      (fun y => (continuous_αq F G hG q y).aestronglyMeasurable) (X.fin q) ((X.fin q).integrable (μp q))
  let Y := (S.toList.map Z).prod
  refine ⟨Y ∘L B, ?_, ?_⟩
  · intro g x
    have h : Commute (π g) Y := Commute.list_prod_right _ _ fun T hT => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hT
      exact commute_integratedIsometricAction (μp q) (αq F G hG q) _ _ (X.fin q) _ (π g)
        (fun y => (commute_αq_αinf F G hG q y g).symm)
    change Y (B (σ g x)) = π g (Y (B x))
    rw [hB g x]
    exact DFunLike.congr_fun h.symm.eq (B x)
  · refine (congrArg (fun T : LL →L[ℂ] LL => T ∘L J) hsplit).trans ?_
    refine ContinuousLinearMap.ext fun x => ?_
    change Y (∫ g, X.inf g • π g (B x) ∂μinf) = Y (B (∫ g, X.inf g • σ g x ∂μinf))
    apply congrArg Y
    refine Eq.trans ?_ (B.integral_comp_comm (isometricActionIntegrand_integrable μinf σ
      (D.factor i).norm_σ (D.factor i).measurable_σ X.inf X.int_inf x))
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => by
      simp only [map_smul, hB])

/-- Trace class descends to the infinite operator at every summand detected by
an untwisted trace. -/
theorem infiniteOperator_traceClass (he : X.twist = ContinuousLinearMap.id ℂ _)
    (ht : X.TraceClass) (hi : X.coeff i ≠ 0) : IsTraceClass (X.infiniteOperator i) := by
  obtain ⟨J, hJ, hne⟩ := X.exists_intertwiner_not_killed i he hi
  obtain ⟨K, hK, h⟩ := X.exists_intertwiner_split i J hJ
  unfold TraceClass at ht
  rw [he] at ht
  exact traceClass_of_intertwiner σ π
    (fun g => RestrictedTensor.inner_map_map_of_norm (σ g) ((D.factor i).norm_σ g))
    (fun g x y => inner_Rb F G hG _ x y) (D.factor i).irreducible_σ A _ ht J K hK hne h

end SpectrumTest
end Tests
end Langlands.Shimura.HarrisClozel
