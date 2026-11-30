import Langlands.Analysis.Meromorphic.SliceMeasurability
import Langlands.Global.AdelicStandardEisensteinContinuationInvariance
import Langlands.Global.AdelicTruncatedEisensteinUniformAsymptoticsReduction
import Langlands.Global.ArthurTruncationFamilyMeasurability

/-! # Measurability of truncated standard Eisenstein families -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {J : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hKP : IsIwasawaCompact (Standard.parabolicHom i ν J) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "P" => Standard.parabolicScheme i ν J
local notation "p" => Standard.parabolicHom i ν J
local notation "l" => Standard.leviToParabolic i ν J
local notation "r" => Standard.unipotentToParabolic i ν J
local notation "Λ" => ComplexCharacterParameter F P
local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "Q₁" => NormOneRationalQuotient F G

/-- The compact-family measurability clause for a standard Eisenstein series
on the norm-one rational quotient, at a fixed truncation parameter. -/
def NormOneTruncationStandardEisensteinFamilyMeasurabilityStatement (Tp : V T)
    {q n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) (C : Set (Fin n → ℝ))
    (μ₁ : Measure A₁) (v : Fin q → A → ℂ) (b : Fin q → Λ → ℂ)
    (E : Λ → A → ℂ) (DE : Set Λ) : Prop :=
  IsCompact C → μ₁.IsHaarMeasure →
  (∀ j, IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p r l) (v j) ∧ Continuous (v j)) →
  (∀ g : A, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
  (∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J R lam → ∀ g,
    E lam g = ∑ j, b j lam * hKP.eisensteinSeries (v j) lam g) →
  (∀ x ∈ C, imaginaryParameter F P (e x) ∈ DE) →
    let μQ := LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
      (isDiscrete_rationalNormOneSubgroup F G) μ₁
    AEStronglyMeasurable (fun z : (Fin n → ℝ) × Q₁ =>
      normOneTruncation hG hi D hK₀ hρ Tp
        (fun g => E (imaginaryParameter F P (e z.1)) g) z.2.out) ((volume.restrict C).prod μQ)

include hν hJ in
/-- Scalar continuation carries measurability and rational invariance from
the regular chamber to the common holomorphy domain. -/
theorem aestronglyMeasurable_normOneTruncation_standardEisensteinFamily (Tp : V T)
    {q n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) (C : Set (Fin n → ℝ))
    (μ₁ : Measure A₁) (v : Fin q → A → ℂ) (b : Fin q → Λ → ℂ)
    (E : Λ → A → ℂ) (DE : Set Λ) :
    NormOneTruncationStandardEisensteinFamilyMeasurabilityStatement hG hi D hK₀ hKP hρ
      Tp e C μ₁ v b E DE := by
  intro hC hμ₁ hv hE ⟨R, hreg⟩ hDE
  let : FiniteDimensional ℂ Λ := (hE 1).1
  let m := Module.finrank ℂ Λ
  let eC : (Fin m → ℂ) ≃ₗ[ℂ] Λ := (Module.finBasis ℂ Λ).equivFun.symm
  let O := {z | IsStandardRegularParameter D J R (eC z)}
  let U := eC ⁻¹' DE
  have hO : IsOpen O := isOpen_setOf_isStandardRegularParameter hi D R eC
  obtain ⟨lam₀, h₀⟩ := exists_isStandardRegularParameter hG hi hν D hJ R
  have hOne : O.Nonempty := ⟨eC.symm lam₀, by simpa only [O, mem_ofPred_eq,
    LinearEquiv.apply_symm_apply] using h₀⟩
  have hM (g : A) : IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) (fun z => E (eC z) g) U := (hE g).2 m eC
  have hm (lam : Λ) (hlam : lam ∈ DE) : Measurable (E lam) := by
    have ht : eC.symm lam ∈ U := by
      simpa only [U, mem_preimage, LinearEquiv.apply_symm_apply] using hlam
    have hpatch (z : Fin m → ℂ) (hz : z ∈ O) : Measurable (fun g : A => E (eC z) g) :=
      measurable_standardEisensteinFamily_of_regular D hKP hreg (fun j => (hv j).2) hz
    have hc : Measurable (fun g : A => E (eC (eC.symm lam)) g) :=
      scalarMeromorphicSliceMeasurability (hM 1).1 (hM 1).2.1 hO hOne hM hpatch (eC.symm lam) ht
    simpa only [LinearEquiv.apply_symm_apply] using hc
  have hinv : ∀ lam ∈ DE, IsLeftInvariantUnder F G (rationalSubgroup F G) (E lam) :=
    standardEisensteinFamilyRationalInvariance hG hi hν D hJ hKP (fun j => (hv j).1) hE hreg
  refine aestronglyMeasurable_normOneTruncation_imaginary_family hG hi hν D hK₀ hρ
    Tp e C μ₁ E DE hC hμ₁ (fun g => hE g) hDE ?_ ?_
  · intro x hx
    exact (hm _ (hDE x hx)).comp measurable_subtype_coe
  · intro x hx δ hδ g
    exact hinv _ (hDE x hx) δ (mem_rationalSubgroup_of_mem_rationalNormOne hδ) g

end Langlands.Global
