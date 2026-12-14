import Langlands.BaseChange.Unitary.SimilitudeSectorPair
import Langlands.BaseChange.Unitary.SimilitudeTensorTrace
import Langlands.BaseChange.Unitary.SimilitudeTorusComparison

/-! # Recombination of the scalar character trace identities -/
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.Global Langlands.GroupScheme Langlands.Shimura
open Langlands.Shimura.FiniteUnitary Langlands.Shimura.AlgebraInvolution.SchemeModel
open Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary


variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  {D : SimilitudeStableBaseChangeGlobalDatum k M L B n l}

local notation "G₀" => globalSimilitudeGroup D.basis D.involution.involution
local notation "G₁" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "τ₀" => unitGaloisAut k L G₀ D.generator
private local instance : IsAffine (G₁).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L G₀
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L G₀).X
private local instance : LocallyOfFiniteType (G₁).X.hom :=
  let _ := AffineWeil.unitBaseChange_isAffine k L G₀
  let _ := AffineWeil.unitBaseChange_locallyOfFiniteType k L G₀
  Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_locallyOfFiniteType k L
    (AffineWeil.unitBaseChange k L G₀).X

open Langlands.Global.AdelicGroupPoints
open scoped CompactlySupported
open Langlands.Analysis.OperatorIdeals
local notation "I₀" => NumberField.InfinitePlace k
local notation "i₁" => restrictedScalarTorus D.basis D.involution.involution L

/-- The archimedean factors are tensors with repeated compact types, and the
upper scalar test pushes forward under the real scalar norm to the lower one. -/
def SimilitudeScalarTransfer (a : SimilitudeGlobalArchimedeanCharts D)
    (f : C_c(InfiniteAdelicGroupPoints k G₀, ℂ)) (φ : C_c(InfiniteAdelicGroupPoints k G₁, ℂ)) : Prop :=
  ∃ (p : SimilitudeArchimedeanSector I₀ n) (h : C_c(SimilitudeArchScalars I₀, ℂ))
      (h' : C_c(SimilitudeArchScalars (I₀ × Fin l), ℂ)),
    f = similitudeChartTensor a.base h p ∧
    φ = similitudeChartTensor a.extension h' (p.repeatTypes 1) ∧
    ∀ q : C(SimilitudeArchScalars I₀, ℂ), (∫ x, h x * q x ∂a.base.measureScalar) =
      ∫ x, h' x * q (similitudeArchScalarNorm l x) ∂a.extension.measureScalar

namespace SimilitudeIsolatingTests
variable {g : RationalGroupPoints k (globalSimilitudeGroup D.basis D.involution.involution)}
  (A : SimilitudeIsolatingTests D g)

/-- Recombine the projected traces at fixed compact types by uniqueness of the
Fourier coefficients of the translated traces on the upper scalar torus. -/
theorem trace_of_sectorPairs (a : SimilitudeGlobalArchimedeanCharts D)
    (ha : a.base.AtLevel A.U) (ha' : a.extension.AtLevel A.W)
    (hs : SimilitudeScalarTransfer a A.f.arch A.φ.arch)
    (pairs : ∀ p χ, Nonempty (A.SectorPair a p χ)) :
    SimilitudeTracePairIdentity D A.d A.d' A.σ A.f.global A.φ.global := by
  obtain ⟨p, h, h', hf, hφ, hpush⟩ := hs
  let aReal := (IsTotallyReal.complexEmbedding_isReal
    (IsAlgClosed.lift : k →ₐ[ℚ] ℂ).toRingHom).embedding
  have hG : IsConnectedReductive G₀ :=
    connectedReductive_similitude_of_signature D.basis D.involution aReal (D.definite aReal)
  have hH : IsConnectedReductive G₁ := connectedReductive_unitWeil (L := L) G₀ hG
  obtain ⟨t, ht, htχ⟩ := a.base.exists_traceCoefficients A.d p 1 hG ha A.f h hf
  let J := similitudeTwistAction k G₁ i₁ A.σ
  obtain ⟨t', ht', htχ'⟩ := a.extension.exists_traceCoefficients A.d' (p.repeatTypes 1) J
    hH ha' A.φ h' hφ
  let := a.extension.measureTorusHaar
  let c := similitudeTraceComparisonScalar n l
  suffices he : ∀ x, t' x = c * t (a.torusNorm x) by
    have he1 := he 1
    rw [map_one a.torusNorm, ht, ht'] at he1
    exact he1
  refine eq_mul_pullback_of_character_integrals a.torusNorm a.torusNorm_surjective
    a.extension.measureTorus a.base.measureTorus a.torusNorm_haar t' t c ?_ ?_
  · intro ζ
    let χ := ζ.comp a.torusNorm
    obtain ⟨P⟩ := pairs p χ
    have hmul : (∫ s, h s * (ζ (a.base.torus s) : ℂ) ∂a.base.measureScalar) =
        ∫ s, h' s * (χ (a.extension.torus s) : ℂ) ∂a.extension.measureScalar := by
      let q : C(SimilitudeArchScalars I₀, ℂ) := ⟨fun s => ζ (a.base.torus s),
        continuous_subtype_val.comp (ζ.continuous.comp a.base.torus.continuous)⟩
      rw [show (∫ s, h s * (ζ (a.base.torus s) : ℂ) ∂a.base.measureScalar) = _ from hpush q]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      change h' s * _ = h' s * (ζ (a.torusNorm (a.extension.torus s)) : ℂ)
      rw [a.torusNorm_compatible]
      rfl
    have he := P.identity
    unfold SimilitudeTracePairIdentity at he
    have he' := htχ' χ P.upper P.upperFinite P.upperProjection
    rw [htχ ζ P.lower P.lowerFinite (P.lowerProjection ζ rfl), hmul]
    refine he'.trans ?_
    rw [show operatorTrace ((similitudeIntegratedAction k G₁ i₁ A.d' P.upper.global).comp J) = _
      from he, mul_left_comm]
    rfl
  · intro χ hχ
    obtain ⟨P⟩ := pairs p χ
    have he := P.identity
    unfold SimilitudeTracePairIdentity at he
    rw [P.lowerZero hχ, operatorTrace_zero, mul_zero] at he
    rw [htχ' χ P.upper P.upperFinite P.upperProjection, show operatorTrace
      ((similitudeIntegratedAction k G₁ i₁ A.d' P.upper.global).comp J) = 0 from he, mul_zero]

end SimilitudeIsolatingTests
end Langlands.BaseChange.Unitary
