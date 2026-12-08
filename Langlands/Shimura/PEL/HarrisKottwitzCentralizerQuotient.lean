import Langlands.Shimura.PEL.HarrisKottwitzCentralizerSlice
import Langlands.Shimura.PEL.HarrisKottwitzQuotient
import Langlands.TraceFormula.TwistedOrbitalProduct
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # The adelic centralizer and its rational subgroup -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzGlobal

open Langlands.CentralSimple Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.KottwitzReal Langlands.Shimura.AlgebraInvolution

variable {A : Type} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A) (γ : σ.similitudes)

local notation "B" => σ.similitudeCentralizerAlgebra γ
local notation "τ" => σ.similitudeCentralizerInvolution γ
local notation "Af" => FiniteAdeles ℚ
local notation "G₁" => normOne σ
local notation "Gf" => σ.FiniteAdelicPoints
local notation "H" => QuotientPoints σ
local notation "C₁" => twistedCentralizer (MonoidHom.id G₁) (normalized σ (σ.diagonalPoints ℝ γ))
local notation "Cf" => twistedCentralizer (MonoidHom.id Gf) (σ.finiteAdelicDiagonal γ)

/-- The inclusion of the rational similitudes of the centralizer algebra. -/
def centralizerRationalInclusion : (τ).similitudes →* σ.similitudes :=
  (τ).map σ (B).val.toRingHom (RingHom.id ℚ)
    (similitudeCentralizerInvolution_val σ γ) (B).val.commutes

private theorem centralizerRationalInclusion_surj_of_commute (x : σ.similitudes)
    (hx : Commute x γ) : ∃ z, centralizerRationalInclusion σ γ z = x := by
  let e := elementCentralizerUnits (F := ℚ) (σ.underlyingUnit γ)
  have hxU : σ.underlyingUnit x ∈ Subgroup.centralizer ({σ.underlyingUnit γ} : Set Aˣ) :=
    Subgroup.mem_centralizer_singleton_iff.mpr (hx.map σ.underlyingUnit).eq
  let u := e.symm ⟨σ.underlyingUnit x, hxU⟩
  have hu : Units.map (B).val.toMonoidHom u = σ.underlyingUnit x := by
    rw [← elementCentralizerUnits_val]
    exact congrArg Subtype.val (e.apply_symm_apply _)
  have hsim : (u, σ.multiplier x) ∈ (τ).similitudes := by
    rw [(τ).mem_similitudes_iff]
    refine (show Function.Injective (B).val from Subtype.val_injective) ?_
    rw [_root_.map_mul, (B).val.commutes]
    change (↑(Units.map (B).val.toMonoidHom u) : A) *
      σ (↑(Units.map (B).val.toMonoidHom u) : A) = _
    rw [hu]
    exact (σ.mem_similitudes_iff x.val).mp x.property
  exact ⟨⟨(u, σ.multiplier x), hsim⟩, Subtype.ext (Prod.ext hu (Units.ext rfl))⟩

private theorem centralizerPoints_diagonal (R : Type) [CommRing R] [Algebra ℚ R]
    (x : (τ).similitudes) :
    (σ.similitudeCentralizerPointsEquiv γ R ((τ).diagonalPoints R x)).val =
      σ.diagonalPoints R (centralizerRationalInclusion σ γ x) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact similitudeCentralizerInclusion_tmul σ γ R 1 ((τ).underlyingUnit x : B)
  · exact Units.ext rfl

private theorem centralizerPoints_realScalar (a : ℝˣ) :
    (σ.similitudeCentralizerPointsEquiv γ ℝ ((τ).realScalarPoint a)).val =
      σ.realScalarPoint a := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact (σ.similitudeCentralizerInclusion γ ℝ).commutes (a : ℝ)
  · exact Units.ext rfl

private theorem centralizerSliceEquiv_rational (x : (τ).similitudes) :
    (centralizerSliceEquiv σ γ (((τ).rationalSlicePoint x).1)).val =
      (rationalPoint σ (centralizerRationalInclusion σ γ x)).1 := by
  let e := σ.similitudeCentralizerPointsEquiv γ ℝ
  let f := (Subgroup.subtype _).comp e.toMonoidHom
  let xR := (τ).diagonalPoints ℝ x
  let xR' := σ.diagonalPoints ℝ (centralizerRationalInclusion σ γ x)
  have hf : f xR = xR' := centralizerPoints_diagonal σ γ ℝ x
  have hscale : (τ).sliceScale xR = scale σ xR' := by
    apply Units.ext
    change Real.sqrt |(multiplier (τ) xR : ℝ)| = Real.sqrt |(multiplier σ xR' : ℝ)|
    rw [← hf]
    rfl
  apply Subtype.ext
  change f (((τ).realScalarPoint ((τ).sliceScale xR))⁻¹ * xR) =
    (scalarPoint σ (scale σ xR'))⁻¹ * xR'
  rw [_root_.map_mul, _root_.map_inv, hf, hscale]
  change (e ((τ).realScalarPoint (scale σ xR'))).val⁻¹ * xR' =
    (scalarPoint σ (scale σ xR'))⁻¹ * xR'
  rw [centralizerPoints_realScalar]
  rfl

private abbrev quotientProductChart : G₁ × Gf ≃ₜ* H := ContinuousMulEquiv.refl _

private theorem quotientProductChart_id (x : G₁ × Gf) :
    MonoidHom.id H (quotientProductChart σ x) =
      quotientProductChart σ (MonoidHom.id G₁ x.1, MonoidHom.id Gf x.2) := rfl

/-- The product of the real slice and finite centralizer point isomorphisms
identifies the adelic slice of the centralizer algebra with the actual centralizer. -/
def centralizerSliceProductEquiv : (τ).SlicePoints ≃ₜ* centralizer σ γ := by
  let r := centralizerSliceEquiv σ γ
  let f := σ.similitudeCentralizerPointsContinuousEquiv γ Af
  let e : (τ).SlicePoints ≃ₜ* C₁ × Cf :=
    ⟨r.toMulEquiv.prodCongr f.toMulEquiv, r.continuous.prodMap f.continuous,
      r.symm.continuous.prodMap f.symm.continuous⟩
  exact e.trans ((prodSubgroupHomeomorph C₁ Cf).symm.trans
    (twistedCentralizerProductEquiv (quotientProductChart σ) (MonoidHom.id G₁)
      (MonoidHom.id Gf) (MonoidHom.id H) (quotientProductChart_id σ) (rationalPoint σ γ)))

theorem centralizerSliceProductEquiv_rational (x : (τ).similitudes) :
    (centralizerSliceProductEquiv σ γ ((τ).rationalSlicePoint x)).val =
      rationalPoint σ (centralizerRationalInclusion σ γ x) := by
  exact Prod.ext (centralizerSliceEquiv_rational σ γ x) (centralizerPoints_diagonal σ γ Af x)

theorem centralizerSliceProductEquiv_map_rational :
    (τ).rationalSliceSubgroup.map (centralizerSliceProductEquiv σ γ).toMonoidHom =
      rationalCentralizer σ γ := by
  ext x
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨centralizerRationalInclusion σ γ z, (centralizerSliceProductEquiv_rational σ γ z).symm⟩
  · rintro ⟨z, hz⟩
    change rationalPoint σ z = (x : H) at hz
    have h : Commute z γ := by
      have hx := x.property
      change (x : H) ∈ twistedCentralizer (MonoidHom.id H) (rationalPoint σ γ) at hx
      rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff, ← hz] at hx
      apply rationalPoint_injective σ
      simpa only [_root_.map_mul] using hx
    obtain ⟨z', hz'⟩ := centralizerRationalInclusion_surj_of_commute σ γ z h
    refine ⟨(τ).rationalSlicePoint z', ⟨z', rfl⟩, Subtype.ext ?_⟩
    change (centralizerSliceProductEquiv σ γ ((τ).rationalSlicePoint z')).val = x.val
    rw [centralizerSliceProductEquiv_rational, hz', hz]

/-- The adelic centralizer isomorphism descends to its quotient by
the rational centralizer. -/
def centralizerSliceQuotientHomeomorph :
    LeftQuotient (τ).rationalSliceSubgroup ≃ₜ LeftQuotient (rationalCentralizer σ γ) :=
  LeftCosetSpace.congrHomeomorph _ _ (centralizerSliceProductEquiv σ γ)
    (centralizerSliceProductEquiv_map_rational σ γ)

end Langlands.Shimura.KottwitzGlobal

namespace Langlands.QuotientIntegration

open MeasureTheory Langlands.BaseChange Langlands.Global

variable {G G' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G'] [BorelSpace G']
  {Γ : Subgroup G} {Γ' : Subgroup G'}
  [MeasurableSpace Γ] [BorelSpace Γ] [MeasurableSpace Γ'] [BorelSpace Γ']
  [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
  [MeasurableSpace (LeftQuotient Γ')] [BorelSpace (LeftQuotient Γ')]

/-- Compatibility with counting measure is preserved by a topological group
isomorphism identifying the two subgroups. -/
theorem isCompatible_map_count (e : G ≃ₜ* G') (he : Γ.map e.toMonoidHom = Γ')
    (μ : Measure G) (ν : Measure (LeftQuotient Γ)) (h : IsCompatible Γ μ Measure.count ν) :
    IsCompatible Γ' (μ.map e) Measure.count
      (ν.map (LeftCosetSpace.congrHomeomorph Γ Γ' e he)) := by
  let eΓ := subgroupContinuousMulEquiv e Γ Γ' fun x => by
    rw [← he, Subgroup.mem_map]
    exact ⟨fun ⟨y, hy, hx⟩ => e.injective hx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  have hcount : Measure.map (eΓ : Γ → Γ') Measure.count = Measure.count := by
    ext S hS
    have hm : Measurable (eΓ : Γ → Γ') := eΓ.continuous.measurable
    rw [Measure.map_apply hm hS, Measure.count_apply (hm hS), Measure.count_apply hS,
      Set.encard_preimage_of_bijective eΓ.bijective]
  have h' := isCompatible_map_equiv e Γ Γ' eΓ (fun _ => rfl)
    (LeftCosetSpace.congrHomeomorph Γ Γ' e he) (fun _ => rfl) μ Measure.count ν h
  simpa only [hcount] using h'

end Langlands.QuotientIntegration
