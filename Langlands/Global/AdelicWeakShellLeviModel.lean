import Langlands.Global.AdelicProperShellRemainderBounds
import Langlands.Global.AdelicCharacteristicLeviShellComparison
import Langlands.Global.AdelicTruncationHaarWeight

/-! # Weak shell remainder data from a Levi-level model

The weak shell data `HasWeakShellRemainderData` of one proper shell contain a bound for the
integral of the product of two weak terms over the lifted shell minus the weighted relative
face integrals. This module states a Levi-level model for that integral
(`HasWeakShellLeviModel`): a function of the split coordinate and the compact variable which
approximates the inner Levi integrals uniformly with exponential decay in the cutoff and whose
integral, multiplied by the coroot Haar weight of the shell, is the sum of the weighted face
integrals. It proves that such a model, together with pointwise bounds of the type (7.17) and
(7.18), gives the weak shell data.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal Classical

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSubgroupPoints PositiveRealTorus
  AdelicGroupPoints.ParabolicIwasawaMeasure AdelicSiegelFactors ArthurTruncation

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
    (Standard.leviScheme fam.i fam.ν ∅))

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "M" => fam.M J
local notation "T" => fam.T
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "B" => relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J)
local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "e" => fam.relativeSplitCoordinatesEquiv J
local notation "Γ" => parabolicRationalNormOneSubgroup (F := F) (fam.p J)
local notation "Y" => LeftCosetSpace Γ
local notation "dY" => LeftCosetSpace.haarQuotientMeasure Γ
  (isDiscrete_parabolicRationalNormOneSubgroup (fam.p J))
local notation "QG" => NormOneRationalQuotient F G
local notation "ΓG" => rationalNormOneSubgroup F G
local notation "rad" => SubgroupFunctor.range (fam.iU J ≫ fam.p J)
local notation "N" => adelicPoints F G rad
local notation "M₁" => normOneSubgroup F M
local notation "ψ" => fam.characteristicShellCoordinates J hK
local notation "dM" => normOneRationalQuotientHaarMeasure F M
local notation "dk" => compactHaarProbability F G K hK.isCompact
set_option quotPrecheck false in
local notation "KM" => K.comap (map F M G (fam.l J ≫ fam.p J)).toMonoidHom
local notation "Lreg[" T₀ "," Tp "]" => fam.characteristicLeviHeightRegion J hK T₀ Tp
local notation "Xshell[" Tp "," S "]" => fam.characteristicCorootSplitShell J Tp S

/-- **A Levi-level model of the weak shell integral** of the proper shell `J`, for the sector
of margin `δ` and the parameters in `B₀`. The functions `u₀ x` and `v₀` on the rational
quotient of `P_J` are invariant under the unipotent radical in the shell coordinates, and there
are a function `ω x t s` of the split coordinate and the compact variable and constants
`B ≥ 0`, `ε > 0` such that, for every `x ∈ B₀` and all cutoffs `T = eT⁻¹ t`, `S = eT⁻¹ s` in the
sector with `T` regular above `R₀` and `‖s‖ ≤ ‖t‖`: `u₀ x · conj v₀` is integrable on the lifted
shell; `ω x t s` is integrable on the split shell for almost every compact point and its split
integrals are integrable over the compact; the inner Levi integrals of the normalized product
differ from `ω x t s` by at most `B e^{-ε ‖t‖}` on the split shell; and `vol J` times the
integral of `ω x t s` is the sum over `I ≤ J` of the weighted relative face integrals. -/
def HasWeakShellLeviModel {m n : ℕ} (eT : V T ≃ₗ[ℝ] (Fin m → ℝ)) (T₀ : V T) (R₀ : ℝ)
    (vol : Idx → ℝ) (u₀ : (Fin n → ℝ) → Y → ℂ) (v₀ : Y → ℂ)
    (data : (Fin n → ℝ) → ∀ I : Idx, fam.UnitaryPairingExpansion I) (δ : ℝ)
    (B₀ : Set (Fin n → ℝ)) : Prop :=
  (∀ (x : Fin n → ℝ) (r : N) (b : B) (q : M₁) (k : K),
    u₀ x (ψ ((r, (b, q)), k)) = u₀ x (ψ ((1, (b, q)), k))) ∧
  (∀ (r : N) (b : B) (q : M₁) (k : K), v₀ (ψ ((r, (b, q)), k)) = v₀ (ψ ((1, (b, q)), k))) ∧
  ∃ (ω : (Fin n → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → X → K → ℂ) (Bω ε : ℝ), 0 ≤ Bω ∧ 0 < ε ∧
    ∀ x ∈ B₀, ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
      fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
      IntegrableOn (fun q => u₀ x q * star (v₀ q))
          (fam.presentedCharacteristicShellLift J hK C T₀ (eT.symm t) (eT.symm s)) dY ∧
        (∀ᵐ k ∂dk, IntegrableOn (fun y => ω x t s y k) (Xshell[eT.symm t, eT.symm s])) ∧
        Integrable (fun k => ∫ y in Xshell[eT.symm t, eT.symm s], ω x t s y k) dk ∧
        (∀ y ∈ Xshell[eT.symm t, eT.symm s], ∀ k : K,
          ‖(∫ q in Lreg[T₀, eT.symm t], fam.normalizedCharacteristicShellLeviFunction J hK
              (fun q => u₀ x q * star (v₀ q)) ((e).symm y) k q ∂dM) - ω x t s y k‖ ≤
            Bω * Real.exp (-(ε * ‖t‖))) ∧
        (vol J : ℂ) * ∫ k, (∫ y in Xshell[eT.symm t, eT.symm s], ω x t s y k) ∂dk =
          ∑ᶠ I : {I : Idx // I ≤ J}, (vol I.val : ℂ) *
            (data x I.val).relativeFaceIntegral I.property (eT.symm t) (eT.symm s)

/-- **Weak shell remainder data from a Levi-level model.** Assume the rational coverings of
`C`, maximality of the inverse image of `K` in the Levi `M_J`, coroot Haar weights `vol`, and
`α(T₀) ≤ R₀` for every simple relative root. Let `δ ≥ 0`. If `u₀ x` and `v₀` are measurable,
satisfy pointwise bounds of the type (7.17), (7.18) on the shell points of `J` (item 1 of
`HasWeakShellRemainderData`), and admit a Levi-level model, then the weak shell remainder data
of `J` hold for `u`, `v` and `data`. -/
def WeakShellRemainderDataOfLeviModelStatement : Prop :=
  IsRationalCovering C → IsMaximalCompactSubgroup F M KM →
  ∀ {vol : Idx → ℝ}, fam.IsTruncationHaarWeight hK vol →
  ∀ (T₀ : V T) (R₀ : ℝ), (∀ α ∈ Δ, eval T α T₀ ≤ R₀) →
  ∀ {m n : ℕ} (eT : V T ≃ₗ[ℝ] (Fin m → ℝ)) (u : (Fin n → ℝ) → QG → ℂ) (v : QG → ℂ)
    (data : (Fin n → ℝ) → ∀ I : Idx, fam.UnitaryPairingExpansion I) (δ : ℝ), 0 ≤ δ →
  ∀ (B₀ : Set (Fin n → ℝ)) (u₀ : (Fin n → ℝ) → Y → ℂ) (v₀ : Y → ℂ),
    (∀ x, Measurable (u₀ x)) → Measurable v₀ →
    (∃ (Mb εb : ℝ) (p : ℕ), 0 < Mb ∧ 0 < εb ∧
      ∀ x ∈ B₀, ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
        fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
        ∀ g ∈ fam.characteristicShellPoints J hK C T₀ (eT.symm t) (eT.symm s),
          ‖u x (LeftCosetSpace.mk ΓG g)‖ ≤
              ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * (1 + ‖t‖) ^ p) ∧
            ‖v (LeftCosetSpace.mk ΓG g)‖ ≤
              ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * (1 + ‖t‖) ^ p) ∧
            ‖u x (LeftCosetSpace.mk ΓG g) - u₀ x (LeftCosetSpace.mk Γ g)‖ ≤
              ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * Real.exp (-(εb * ‖t‖))) ∧
            ‖v (LeftCosetSpace.mk ΓG g) - v₀ (LeftCosetSpace.mk Γ g)‖ ≤
              ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * Real.exp (-(εb * ‖t‖)))) →
    fam.HasWeakShellLeviModel J hK C eT T₀ R₀ vol u₀ v₀ data δ B₀ →
    fam.HasWeakShellRemainderData hK C eT J T₀ R₀ vol u v data δ B₀

/-- Two positive multiples of one measure carried by the same map to a measure with a set of
finite positive mass have equal scalars. -/
private theorem smul_eq_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {f : α → β} {μ₀ : Measure α} {ν : Measure β} {a b : ℝ≥0∞}
    (ha : MeasurePreserving f (a • μ₀) ν) (hb : MeasurePreserving f (b • μ₀) ν) {s : Set β}
    (hs0 : ν s ≠ 0) (hstop : ν s ≠ ⊤) : a = b := by
  have h1 := ha.map_eq
  have h2 := hb.map_eq
  have hmeas : AEMeasurable f μ₀ := ha.measurable.aemeasurable
  rw [Measure.map_smul _ hmeas] at h1 h2
  have e1 := congrArg (fun m : Measure β => m s) h1
  have e2 := congrArg (fun m : Measure β => m s) h2
  simp only [Measure.smul_apply, smul_eq_mul] at e1 e2
  set w := Measure.map f μ₀ s
  have hw0 : w ≠ 0 := fun h => hs0 (by rw [← e2, h, mul_zero])
  have hwtop : w ≠ ⊤ := fun h => hstop (by
    rw [← e2, h]
    refine ENNReal.mul_top ?_
    intro hb0
    rw [hb0, h, zero_mul] at e2
    exact hs0 e2.symm)
  exact (ENNReal.mul_left_inj hw0 hwtop).mp (e1.trans e2.symm)

/-- Polynomial growth is absorbed by half of an exponential rate. -/
private theorem exists_one_add_pow_mul_exp_le {ε : ℝ} (hε : 0 < ε) (r : ℕ) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ R : ℝ, 0 ≤ R →
      (1 + R) ^ r * Real.exp (-(ε * R)) ≤ Cp * Real.exp (-(ε / 2 * R)) := by
  have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hpow : 0 < (ε / 2) ^ r := pow_pos (half_pos hε) r
  refine ⟨r.factorial * Real.exp (ε / 2) / (ε / 2) ^ r, by positivity, fun R hR => ?_⟩
  have hx : 0 ≤ ε / 2 * (1 + R) := by positivity
  have h := Real.pow_div_factorial_le_exp _ hx r
  rw [div_le_iff₀ hfac, mul_pow] at h
  have h1 : (1 + R) ^ r ≤ Real.exp (ε / 2 * (1 + R)) * r.factorial / (ε / 2) ^ r := by
    rw [le_div_iff₀ hpow]
    linarith
  calc (1 + R) ^ r * Real.exp (-(ε * R))
      ≤ (Real.exp (ε / 2 * (1 + R)) * r.factorial / (ε / 2) ^ r) * Real.exp (-(ε * R)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = r.factorial / (ε / 2) ^ r * (Real.exp (ε / 2 * (1 + R)) * Real.exp (-(ε * R))) := by
        ring
    _ = r.factorial / (ε / 2) ^ r * (Real.exp (ε / 2) * Real.exp (-(ε / 2 * R))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
    _ = r.factorial * Real.exp (ε / 2) / (ε / 2) ^ r * Real.exp (-(ε / 2 * R)) := by ring

set_option maxHeartbeats 2600000 in
/-- Apply `characteristicLeviShellComparison` with the uniform Levi bound, identify its scalar
with the coroot Haar weight, replace the integrated model by the face integrals, and absorb the
polynomial volume factor into half of the exponential rate. -/
theorem weakShellRemainderData_of_leviModel :
    fam.WeakShellRemainderDataOfLeviModelStatement J hK C := by
  intro hcov hKM vol hvol T₀ R₀ hT₀ m n eT u v data δ hδ B₀ u₀ v₀ hu₀ hv₀ hpt hmodel
  obtain ⟨hinvu, hinvv, ω, Bω, ε, hBω, hε, hω⟩ := hmodel
  obtain ⟨c, hc, hgroup, A, hA, V₀, hV₀, -, hcomp⟩ := fam.characteristicLeviShellComparison J hK C eT
  have hcvol : (c : ℝ) = vol J := by
    obtain ⟨hpos, hvJ⟩ := hvol J
    obtain ⟨K₀⟩ : Nonempty (TopologicalSpace.PositiveCompacts (normOneSubgroup F G)) :=
      inferInstance
    have hs0 : (Measure.haar : Measure (normOneSubgroup F G)) (K₀ : Set (normOneSubgroup F G)) ≠
        0 := (Measure.measure_pos_of_nonempty_interior _ K₀.interior_nonempty).ne'
    have hstop : (Measure.haar : Measure (normOneSubgroup F G)) (K₀ : Set (normOneSubgroup F G)) ≠
        ⊤ := K₀.isCompact.measure_lt_top.ne
    have heq : (c : ℝ≥0∞) = ENNReal.ofReal (vol J) :=
      smul_eq_of_measurePreserving hgroup hvJ hs0 hstop
    have hr := congrArg ENNReal.toReal heq
    rwa [ENNReal.toReal_ofReal hpos.le, ENNReal.coe_toReal] at hr
  obtain ⟨Cp, hCp, hCpb⟩ := exists_one_add_pow_mul_exp_le hε (Fintype.card (fam.relativeSimpleRoots J))
  obtain ⟨Mb, εb, p, hMb, hεb, hpts⟩ := hpt
  set r := Fintype.card (fam.relativeSimpleRoots J) with hr
  have hc0 : (0 : ℝ) ≤ c := NNReal.coe_nonneg c
  have hK₁ : 0 ≤ (c : ℝ) * V₀ * A ^ r * Bω :=
    mul_nonneg (mul_nonneg (mul_nonneg hc0 hV₀.le) (pow_nonneg hA.le r)) hBω
  refine ⟨u₀, v₀, Mb, εb, (c : ℝ) * V₀ * A ^ r * Bω * Cp, ε / 2, p, hu₀, hv₀, hMb, hεb,
    mul_nonneg hK₁ hCp, half_pos hε, fun x hx t ht s hs hreg hst =>
      ⟨hpts x hx t ht s hs hreg hst, ?_⟩⟩
  obtain ⟨hI, hωi, hωi', hLb, hid⟩ := hω x hx t ht s hs hreg hst
  have hcut : ∀ α ∈ Δ, 0 ≤ eval T α (eT.symm t - T₀) := fun α hα => by
    rw [map_sub, sub_nonneg]
    exact (hT₀ α hα).trans (hreg.2 α hα)
  have hS : ∀ α ∈ J.val, 0 ≤ eval T α (eT.symm s) := fun α hα =>
    (mul_nonneg hδ (norm_nonneg s)).trans (hs.2 α (J.property hα))
  let f : Y → ℂ := fun q => u₀ x q * star (v₀ q)
  have hf : Measurable f := (hu₀ x).mul (continuous_star.measurable.comp hv₀)
  have hinv : ∀ (r' : N) (b : B) (q : M₁) (k : K),
      f (ψ ((r', (b, q)), k)) = f (ψ ((1, (b, q)), k)) := fun r' b q k => by
    simp only [f, hinvu x r' b q k, hinvv r' b q k]
  have key := hcomp hKM hcov T₀ (eT.symm t) (eT.symm s) hcut hS f hf hI hinv (ω x t s)
    (Bω * Real.exp (-(ε * ‖t‖))) (mul_nonneg hBω (Real.exp_nonneg _)) hωi hωi' hLb
  rw [LinearEquiv.apply_symm_apply] at key
  rw [← hid, ← hcvol]
  refine key.trans ?_
  have hst' : (1 + ‖s‖) ^ r ≤ (1 + ‖t‖) ^ r :=
    pow_le_pow_left₀ (by positivity) (by linarith) r
  have hpoly := hCpb ‖t‖ (norm_nonneg t)
  calc (c : ℝ) * (V₀ * (A * (1 + ‖s‖)) ^ r) * (Bω * Real.exp (-(ε * ‖t‖)))
      = (c : ℝ) * V₀ * A ^ r * Bω * ((1 + ‖s‖) ^ r * Real.exp (-(ε * ‖t‖))) := by
        rw [mul_pow]
        ring
    _ ≤ (c : ℝ) * V₀ * A ^ r * Bω * ((1 + ‖t‖) ^ r * Real.exp (-(ε * ‖t‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hst' (Real.exp_nonneg _)) hK₁
    _ ≤ (c : ℝ) * V₀ * A ^ r * Bω * (Cp * Real.exp (-(ε / 2 * ‖t‖))) :=
        mul_le_mul_of_nonneg_left hpoly hK₁
    _ = (c : ℝ) * V₀ * A ^ r * Bω * Cp * Real.exp (-(ε / 2) * ‖t‖) := by
        rw [neg_mul]
        ring

end Langlands.Global.StandardParabolicFamily
