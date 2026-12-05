import Langlands.Shimura.Unitary.HarrisUnitaryTestIntertwiner
import Langlands.Representation.Archimedean.CompactIsotypicProjection
import Langlands.Analysis.OperatorTraceProof

/-!
# Cohomology detected by the product test at infinity

The character average over the complementary factors is an isotypic projection
divided by the dimension of the selected type. The same dimension occurs in
trace transfer to the multiplicity representation of the distinguished factor.
-/

noncomputable section

open MeasureTheory Langlands.Archimedean Langlands.Analysis.OperatorIdeals
  Langlands.Shimura.ClozelRealPlace
open scoped CompactlySupported InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura

attribute [local instance] complexGroup_borelSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {σ : (harrisArchimedeanInvolution n I d).unitary →* E →L[ℂ] E}
  {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ξK : Representation ℂ (harrisArchimedeanInvolution n I d).unitary W}
  {M : Subrepresentation (harrisFactorComplementRep ξK)}

set_option hygiene false in
local notation "G₀" => (harrisArchimedeanInvolution n I d).unitary
set_option hygiene false in
local notation "G₁" => (noncompactInvolution n).unitary
set_option hygiene false in
local notation "K₁" => harrisUnitaryK n Unit ()
set_option hygiene false in
local notation "Kc" => harrisFactorComplement n d
set_option hygiene false in
local notation "inc" => harrisFactorInclusion (I := I) n d
set_option hygiene false in
local notation "V" => (harrisUnitaryFinite σ).toSubmodule

section Image

variable (T₀ : harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M)

/-- Identify the dual coefficient type with the image of its nonzero intertwiner. -/
def harrisCoefficientImageEquiv (hM : IsAtom M) (hT₀ : T₀ ≠ 0) :
    Module.Dual ℂ M.toSubmodule ≃ₗ[ℂ] harrisCoefficientImage T₀ :=
  LinearEquiv.ofInjective _ (harrisCoefficientImageMap_injective hM hT₀)

omit [Fintype I] in
private theorem harrisCoefficientImageEquiv_conj_apply (hM : IsAtom M) (hT₀ : T₀ ≠ 0)
    (c : Kc) (y : harrisCoefficientImage T₀) :
    (((harrisCoefficientImageEquiv T₀ hM hT₀).conj (M.toRepresentation.dual c) y :
      harrisCoefficientImage T₀) : E) = σ c (y : E) := by
  let e := harrisCoefficientImageEquiv T₀ hM hT₀
  obtain ⟨w, rfl⟩ := e.surjective y
  change ((e.conj (M.toRepresentation.dual c) (e w) : harrisCoefficientImage T₀) : E) =
    σ c ((e w : harrisCoefficientImage T₀) : E)
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
  exact harrisCoefficientImageMap_dual T₀ c w

omit [Fintype I] in
/-- Transport of the character of the dual coefficient type to the image matrix type. -/
theorem trace_harrisCoefficientImageType (hM : IsAtom M) (hT₀ : T₀ ≠ 0) (c : Kc) :
    Matrix.trace (harrisCoefficientImageType T₀ c) =
      LinearMap.trace ℂ (Module.Dual ℂ M.toSubmodule) (M.toRepresentation.dual c) := by
  let b := harrisCoefficientImageBasis T₀
  let e := harrisCoefficientImageEquiv T₀ hM hT₀
  let A := e.conj (M.toRepresentation.dual c)
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis A = harrisCoefficientImageType T₀ c := by
    ext i j
    rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply, Submodule.coe_inner]
    change ⟪(b i : E), (A (b j) : E)⟫_ℂ = ⟪(b i : E), σ c (b j : E)⟫_ℂ
    rw [harrisCoefficientImageEquiv_conj_apply T₀ hM hT₀ c (b j)]
  rw [← hmat, ← LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
  exact LinearMap.trace_conj' _ e

omit [Fintype I] in
private theorem continuous_harrisComplementOrbit (hσ : IsContinuousRepresentation σ) :
    Continuous fun p : Kc × E => σ p.1 p.2 :=
  hσ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

omit [Fintype I] in
/-- The image matrix type has continuous entries since they are Hilbert matrix coefficients. -/
theorem continuous_harrisCoefficientImageType (hσ : IsContinuousRepresentation σ) :
    Continuous (harrisCoefficientImageType T₀) := by
  apply continuous_matrix
  intro i j
  let b := harrisCoefficientImageBasis T₀
  change Continuous fun c : Kc => ⟪(b i : E), σ c (b j : E)⟫_ℂ
  exact continuous_const.inner
    ((continuous_harrisComplementOrbit hσ).comp (continuous_id.prodMk continuous_const))

omit [Fintype I] in
private theorem finrank_harrisCoefficientImage_ne_zero (hT₀ : T₀ ≠ 0) :
    Module.finrank ℂ (harrisCoefficientImage T₀) ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_harrisCoefficientImageMap_ne_zero hT₀
  exact (Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨_, harrisCoefficientImageMap_mem T₀ w⟩, fun h => hw (congrArg Subtype.val h)⟩).ne'

end Image

section Trace

variable [CompleteSpace E] [MeasurableSpace Kc] [BorelSpace Kc] (ν : Measure Kc)
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsInvInvariant]

set_option hygiene false in
local notation "dimF" => Module.finrank ℂ (harrisCoefficientImage T₀)
set_option hygiene false in
local notation "P" =>
  (Langlands.Analysis.isotypicSubspace σ Kc dimF (harrisCoefficientImageType T₀)).starProjection

set_option maxHeartbeats 600000 in
/-- The isotypic projection for the image of the dual type is the compact average weighted by
the coefficient character and the dimension of the image. -/
theorem harrisCoefficientImageProjection_apply
    (T₀ : harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M)
    (hσ : IsContinuousRepresentation σ) (hu : ∀ (c : Kc) v w, ⟪σ c v, σ c w⟫_ℂ = ⟪v, w⟫_ℂ)
    (hM : IsAtom M) (hT₀ : T₀ ≠ 0) (x : E) :
    P x = (dimF : ℂ) • ∫ c : Kc, LinearMap.trace ℂ M.toSubmodule (M.toRepresentation c) •
      σ c x ∂ν := by
  let : CompactSpace Kc := compactSpace_harrisFactorComplement
  let : SecondCountableTopology (I → Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (I → Fin n → Fin n → ℂ))
  let : SecondCountableTopology (I → Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology (I → Matrix (Fin n) (Fin n) ℂ)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  let : SecondCountableTopology G₀ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology Kc := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let τ := harrisCoefficientImageType T₀
  have hτc := continuous_harrisCoefficientImageType T₀ hσ
  have hτu : ∀ c, τ c ∈ Matrix.unitaryGroup (Fin dimF) ℂ :=
    subspaceMatrixHom_mem_unitaryGroup _ _ hu
  have hτi := subspaceMatrixHom_irreducible (harrisCoefficientImageBasis T₀)
    (harrisCoefficientImage_stable T₀) (harrisCoefficientImage_irreducible hM T₀)
  have hχ (c : Kc) : star (Matrix.trace (τ c)) =
      LinearMap.trace ℂ M.toSubmodule (M.toRepresentation c) := by
    calc
      star (Matrix.trace (τ c)) = Matrix.trace (τ c⁻¹) := by
        rw [map_inv_eq_star τ hτu c, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
      _ = _ := (trace_harrisCoefficientImageType T₀ hM hT₀ c⁻¹).trans
        (trace_harrisComplementRep_dual_inv c)
  have hP := compactAverage_isotypicWeight σ Kc ν (continuous_harrisComplementOrbit hσ)
    τ hu hτc hτu hτi
  calc
    P x = ∫ c, isotypicWeight τ hτc c • σ c x ∂ν :=
      (DFunLike.congr_fun hP x).symm
    _ = _ := by simp only [isotypicWeight_apply, hχ, mul_smul, integral_smul]

variable (μU : Measure G₁) [μU.IsHaarMeasure]

set_option maxHeartbeats 900000 in
/-- If the factor test composed with the unscaled compact character average is trace class
with nonzero trace, the integrated test on the corresponding multiplicity representation
has the same trace. -/
theorem exists_hasTrace_harrisMultiplicityAction_of_characterIntegral
    (hσ : IsContinuousRepresentation σ) (hu : ∀ (c : Kc) v w, ⟪σ c v, σ c w⟫_ℂ = ⟪v, w⟫_ℂ)
    (hM : IsAtom M)
    (hMcont : ∀ (ℓ : M.toSubmodule →ₗ[ℂ] ℂ) (w : M.toSubmodule),
      Continuous fun c : Kc => ℓ (M.toRepresentation c w))
    (f : C_c(G₁, ℂ)) (hf : IsBiFinite K₁ f)
    (Y Z : E →L[ℂ] E) (hY : ∀ x, Y x = ∫ a : G₁, f a • σ (inc a) x ∂μU)
    (hZ : ∀ x, Z x = Y (∫ c : Kc, LinearMap.trace ℂ M.toSubmodule (M.toRepresentation c) •
      σ c x ∂ν)) (htc : IsTraceClass Z) (ht : operatorTrace Z ≠ 0) :
    ∃ T₀ : harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M, T₀ ≠ 0 ∧
      HasTrace (harrisMultiplicityAction T₀) μU f 1 (operatorTrace Z) := by
  have hx : ∃ x, Z x ≠ 0 := by
    by_contra! h
    have hzero : Z = 0 := ContinuousLinearMap.ext h
    exact ht (hzero ▸ operatorTrace_zero)
  obtain ⟨x, hx⟩ := hx
  obtain ⟨T₀, hT₀⟩ := exists_harrisCoefficientHom_of_characterIntegral ν μU hσ hMcont f hf
    Y hY x (hZ x ▸ hx)
  let τ := harrisCoefficientImageType T₀
  have hτu : ∀ c, τ c ∈ Matrix.unitaryGroup (Fin dimF) ℂ :=
    subspaceMatrixHom_mem_unitaryGroup _ _ hu
  have hτi := subspaceMatrixHom_irreducible (harrisCoefficientImageBasis T₀)
    (harrisCoefficientImage_stable T₀) (harrisCoefficientImage_irreducible hM T₀)
  have hd0 := finrank_harrisCoefficientImage_ne_zero T₀ hT₀
  have hYP : Y ∘L P = (dimF : ℂ) • Z := by
    ext y
    change Y (P y) = (dimF : ℂ) • Z y
    rw [harrisCoefficientImageProjection_apply ν T₀ hσ hu hM hT₀ y, map_smul, ← hZ y]
  have hYPtc : IsTraceClass (Y ∘L P) := hYP ▸ isTraceClass_smul (dimF : ℂ) Z htc
  have hrep : IsContinuousRepresentation (σ.comp inc) :=
    hσ.comp ((continuous_harrisFactorInclusion n d).comp continuous_fst |>.prodMk continuous_snd)
  have hYf (v : E) : Integrable (fun a : G₁ => f a • σ (inc a) v) μU ∧
      Y v = ∫ a : G₁, f a • σ (inc a) v ∂μU :=
    ⟨integrable_testWeightedOrbit μU _ hrep f v, hY v⟩
  obtain ⟨T, hTtc, hTtr, hTint⟩ :=
    exists_integral_trace_multiplicityAction (π := σ) (K := Kc) (τ := τ) μU inc
      harrisFactorInclusion_commute_complement (f : G₁ → ℂ) hu hτu hτi hd0 hYf hYPtc
  have hscale : operatorTrace (Y ∘L P) = (dimF : ℂ) * operatorTrace Z :=
    (congrArg operatorTrace hYP).trans (operatorTrace_smul _ _ htc)
  exact ⟨T₀, hT₀, T, hTtc, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd0) (hTtr.trans hscale),
    fun y => by simpa only [one_apply_eq_self] using hTint y⟩

set_option maxHeartbeats 600000 in
/-- Nonzero trace of the product real test implies nonzero relative cohomology. The test
at the distinguished factor is the Euler–Poincaré test for the coefficient multiplicity
of `M`. The tests on the complementary factors give the character of `M`. -/
theorem exists_nontrivial_harrisUnitaryTensorCohomology_of_characterIntegral
    (hσ : IsContinuousRepresentation σ) (hu : ∀ (g : G₀) v w, ⟪σ g v, σ g w⟫_ℂ = ⟪v, w⟫_ℂ)
    (hirr : IsTopologicallyIrreducible σ)
    (πV : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hGK : (harrisUnitaryPair n I d).IsGKModule (harrisUnitaryFinite σ).toRepresentation πV)
    (hd : ∀ (c : ℝ → G₀) (X : HarrisUnitaryLieAlgebra n I),
      IsHarrisUnitaryTangent c X → ∀ v : V,
        HasDerivAt (fun t => σ (c t) (v : E)) (πV X v : E) 0)
    {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W} (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (hirrξ : IsIrreducibleLieRepresentation ξ) (hM : IsAtom M)
    (hMcont : ∀ (ℓ : M.toSubmodule →ₗ[ℂ] ℂ) (w : M.toSubmodule),
      Continuous fun c : Kc => ℓ (M.toRepresentation c w))
    {κ : Fin n → ℤ} {μG : Measure (ComplexGroup n)} {φ : ComplexGroup n → ℂ} (f : C_c(G₁, ℂ))
    (hpair : IsNoncompactPlaceTestPair κ (harrisFactorMultiplicityK M)
      (harrisFactorMultiplicityLie M hξ) μG μU φ f)
    (Y Z : E →L[ℂ] E) (hY : ∀ x, Y x = ∫ a : G₁, f a • σ (inc a) x ∂μU)
    (hZ : ∀ x, Z x = Y (∫ c : Kc, LinearMap.trace ℂ M.toSubmodule (M.toRepresentation c) •
      σ c x ∂ν)) (htc : IsTraceClass Z) (ht : operatorTrace Z ≠ 0) :
    ∃ i ≤ 2 * (n - 1), Nontrivial
      (harrisUnitaryTensorCohomology (harrisUnitaryFinite σ).toRepresentation πV ξK ξ i) := by
  obtain ⟨T₀, hT₀, htrace⟩ :=
    exists_hasTrace_harrisMultiplicityAction_of_characterIntegral ν μU hσ (fun c => hu c) hM hMcont
      f hpair.2.2.2.1 Y Z hY hZ htc ht
  exact exists_nontrivial_harrisUnitaryTensorCohomology_of_multiplicityTrace (T₀ := T₀) (πV := πV)
    hσ hu hirr hGK hd hξ hirrξ hM hT₀ hpair htrace ht

end Trace

end Langlands.Shimura
