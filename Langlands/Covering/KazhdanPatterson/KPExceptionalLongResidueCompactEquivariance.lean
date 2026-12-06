import Langlands.Covering.GenuineBorelCompactIntertwining
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationFromConstantTerm
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelSmallRank

/-! # Compact right equivariance of the exceptional long residue -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.GeneralLinear MeasureTheory NumberField
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.Meromorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ω : kpPowerCenterPreimage D c →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "L" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ ω

/-- Every exceptional long residue of a continued intertwining integral commutes with right
translation by elements over the standard compact subgroup, on a nontrivial residue filter. -/
abbrev KPExceptionalLongResidueCompactEquivariance
    (l : Fin r → ℝ)
    (μ : @Measure (Adeles K) (borel (Adeles K)))
    (Λ : Fin r → Fin r → ℂ → ℂ) (Iw : (Fin r → ℂ) → (E → ℂ) → E → ℂ)
    (V : Set (Fin r → ℂ)) : Prop :=
  (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
    ∀ f ∈ S, ∀ (g : E) (t : Fin r → Ideles K), IsBorelIwasawaDiagonal (p g) t →
      letI := D.adelicTopology
      borelIntertwiningIntegral L μ Fin.revPerm (flatBorelFamily p f ν) g =
        borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g) →
  (∀ f ∈ S, ∀ g : E, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Iw ν f g) V) →
  NeBot (𝓝[{ν : Fin r → ℂ | ν ∈ V ∧
    ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}] 0) →
  ∀ Ĩ : (E → ℂ) → E → ℂ, IsKPExceptionalResidue D S Λ Iw V Ĩ →
    ∀ f ∈ S, ∀ h : E, p h ∈ PrimitiveAdelicHeight.standardCompact K r →
      Ĩ (Whittaker.rightTranslation ℂ E h f) = Whittaker.rightTranslation ℂ E h (Ĩ f)

theorem kpExceptionalLongResidueCompactEquivariance
    (l : Fin r → ℝ)
    (μ : @Measure (Adeles K) (borel (Adeles K)))
    (Λ : Fin r → Fin r → ℂ → ℂ) (Iw : (Fin r → ℂ) → (E → ℂ) → E → ℂ)
    (V : Set (Fin r → ℂ)) :
    KPExceptionalLongResidueCompactEquivariance D c hOpen hπ hA σ hσ ω l μ Λ Iw V := by
  intro hchamber hmero hfilter Ĩ hresidue f hf h hh
  let := D.adelicTopology
  let := hfilter
  let W : Set (Fin r → ℂ) := {ν | IsKPEisensteinDominant (fun i => l i + (ν i).re)}
  have hW : IsOpen W := by
    have heq : W = (borelZeroSumProjection r) ⁻¹' kpEisensteinZeroSumDominantChamber l := by
      ext ν
      change IsKPEisensteinDominant (fun i => l i + (ν i).re) ↔
        IsKPEisensteinDominant (fun i => l i + ((borelZeroSumProjection r ν).val i).re)
      simp only [IsKPEisensteinDominant, borelZeroSumProjection_apply, Complex.sub_re]
      constructor <;> intro H i j hij <;> have h := H i j hij <;> linarith
    rw [heq]
    exact (kpEisensteinZeroSumDominantChamber_isOpen l).preimage (borelZeroSumProjection r).continuous
  have hWne : W.Nonempty := by
    obtain ⟨ν, hν⟩ := kpEisensteinZeroSumDominantChamber_nonempty l
    exact ⟨ν.val, hν⟩
  have hval {ν : Fin r → ℂ} (hν : ν ∈ W) {f' : E → ℂ} (hf' : f' ∈ S) (g : E) :
      Iw ν f' g = borelFlatIntertwiningInCompactPicture L μ Fin.revPerm ν f' g := by
    obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
    have hI := hchamber ν hν f' hf' g t ht
    change borelIntertwiningIntegral L μ Fin.revPerm (flatBorelFamily p f' ν) g =
      borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f' g at hI
    have hn : borelHeightCharacter (fun i => ν (Fin.rev i)) t ≠ 0 := by
      rw [borelHeightCharacter_eq_exp_sum]
      exact Complex.exp_ne_zero _
    rw [borelFlatIntertwiningInCompactPicture_eq L μ Fin.revPerm ν f' ht,
      Fin.revPerm_symm, hI, ← mul_assoc]
    change Iw ν f' g = ((borelHeightCharacter (fun i => ν (Fin.rev i)) t)⁻¹ *
      borelHeightCharacter (fun i => ν (Fin.rev i)) t) * Iw ν f' g
    rw [inv_mul_cancel₀ hn, one_mul]
  have hf' : Whittaker.rightTranslation ℂ E h f ∈ S :=
    rightTranslation_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf h
  funext g
  have heq := eqOn_borelFlatIntertwiningContinuation_comp_right_of_mem_standardCompact
    L μ Fin.revPerm f g hh hW hWne (hmero _ hf' g) (hmero f hf (g * h))
    (fun _ hν => hval hν hf' g) (fun _ hν => hval hν hf (g * h))
  let B : Set (Fin r → ℂ) := {ν | ν ∈ V ∧
    ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}
  let norm (ν : Fin r → ℂ) :=
    (∏ ij ∈ Finset.univ.filter (fun ij : Fin r × Fin r => ij.1 < ij.2),
      Λ ij.1 ij.2 (n * (ν ij.1 - ν ij.2)))⁻¹
  have hsame : (fun ν => norm ν * Iw ν f (g * h)) =ᶠ[𝓝[B] 0]
      (fun ν => norm ν * Iw ν (Whittaker.rightTranslation ℂ E h f) g) := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : Fin r → ℂ)) (s := B)] with ν hν
    exact congrArg (norm ν * ·) (heq hν.1).symm
  exact tendsto_nhds_unique (hresidue _ hf' g) ((hresidue f hf (g * h)).congr' hsame)

end Langlands.KazhdanPatterson
