import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussLineContinuation
import Mathlib.Analysis.Complex.Convex

/-! # Comparison on the Eisenstein convergence chamber -/

noncomputable section

set_option autoImplicit false

open Filter Set Topology
open Langlands.Analysis.Meromorphic Langlands.Global
open scoped Manifold NumberField

namespace Langlands.KazhdanPatterson

private theorem eqOn_of_meromorphic_of_eqOn_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {U O W : Set E} (hf : IsMeromorphicOn 𝓘(ℂ, E) f U)
    (hO : IsOpen O) (hcO : IsPreconnected O) (hg : DifferentiableOn ℂ g O)
    (hW : IsOpen W) (hWO : W ⊆ O) (hne : W.Nonempty) (heq : EqOn f g (W ∩ U)) :
    EqOn f g (O ∩ U) := by
  obtain ⟨hU, hdU, hhol, hlocal⟩ := hf
  have hf' := isHolomorphicOn_iff_differentiableOn_scalar.mp hhol
  let A := interior (O ∩ {x | x ∈ U → f x = g x})
  have hWA : W ⊆ A :=
    hW.subset_interior_iff.mpr fun x hx => ⟨hWO hx, fun hxU => heq ⟨hx, hxU⟩⟩
  have hclosed : closure A ∩ O ⊆ A := by
    rintro x ⟨hxA, hxO⟩
    obtain ⟨P, hP, hcP, hxP, d, p, hd, hdnz, hp, hdf⟩ := hlocal x
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hP.inter hO) x ⟨hxP, hxO⟩
    let B := Metric.ball x r
    have hB : IsOpen B := Metric.isOpen_ball
    have hxB : x ∈ B := Metric.mem_ball_self hr
    have hBP : B ⊆ P := fun _ hy => (hball hy).1
    have hBO : B ⊆ O := fun _ hy => (hball hy).2
    let q : E → ℂ := fun y => p y - d y * g y
    have hq : DifferentiableOn ℂ q B :=
      ((isHolomorphicOn_iff_differentiableOn_scalar.mp hp).mono hBP).sub
        ((hd.differentiableOn.mono hBP).mul (hg.mono hBO))
    have hBA : IsOpen (B ∩ A) := hB.inter isOpen_interior
    have hBAne := mem_closure_iff.mp hxA B hB hxB
    have hzero : EqOn q 0 ((B ∩ A) ∩ U) := by
      rintro y ⟨⟨hyB, hyA⟩, hyU⟩
      have hymul : d y * f y = p y := hdf y ⟨hyU, hBP hyB⟩
      change p y - d y * g y = 0
      rw [← hymul, (interior_subset hyA).2 hyU, sub_self]
    have hzeroBA : EqOn q 0 (B ∩ A) :=
      hzero.of_subset_closure (hq.continuousOn.mono inter_subset_left) continuousOn_const
        inter_subset_left (by
          simpa only [inter_comm] using hdU.open_subset_closure_inter hBA)
    have hzeroB := differentiableOn_eqOn_zero_of_isPreconnected hq hB
      (convex_ball x r).isPreconnected hBA inter_subset_left hBAne hzeroBA
    apply (hB.subset_interior_iff.mpr ?_) hxB
    refine fun y hyB => ⟨hBO hyB, fun hyU => ?_⟩
    by_contra hyne
    let D := (B ∩ U) ∩ (fun z => f z - g z) ⁻¹' ({0}ᶜ : Set ℂ)
    have hD : IsOpen D :=
      ((hf'.mono inter_subset_right).sub
        (hg.mono (inter_subset_left.trans hBO))).continuousOn.isOpen_inter_preimage
          (hB.inter hU) isClosed_singleton.isOpen_compl
    have hyD : y ∈ D := ⟨⟨hyB, hyU⟩, sub_ne_zero.mpr hyne⟩
    have hdD : EqOn d 0 D := by
      rintro z ⟨⟨hzB, hzU⟩, hz⟩
      have hzq : p z - d z * g z = 0 := hzeroB hzB
      have hzdf : d z * f z = p z := hdf z ⟨hzU, hBP hzB⟩
      have hzprod : d z * (f z - g z) = 0 := by
        rwa [mul_sub, hzdf]
      exact (mul_eq_zero.mp hzprod).resolve_right hz
    have hdP := differentiableOn_eqOn_zero_of_isPreconnected hd.differentiableOn hP
      hcP.2 hD (fun z hz => hBP hz.1.1) ⟨y, hyD⟩ hdD
    obtain ⟨z, hzP, hdz⟩ := hdnz
    exact hdz (hdP hzP)
  have hOA : O ⊆ A := hcO.subset_of_closure_inter_subset isOpen_interior
    (hne.mono fun x hx => ⟨hWO hx, hWA hx⟩) hclosed
  exact fun x hx => (interior_subset (hOA hx.1)).2 hx.2

/-- The parameter chamber in which the real inducing gap is greater than one
for a Gauss character of absolute exponent `σ`. -/
def kpRankTwoGaussEisensteinChamber (σ : ℝ) : Set (Fin 2 → ℂ) :=
  {ν | 2 < σ + (kpRankTwoRootGap ν).re}

universe u

variable {K : Type u} [Field K] [NumberField K]
variable {S : Finset (FinitePlace K)} {n : ℕ} [NeZero n]

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

/-- Norm-line continuation follows from the Whittaker comparison in the region
`2 < σ + Re(ν₀ - ν₁)` and local regularity and pole bounds. -/
theorem exists_kpGaussNormLineContinuation_of_strong_chamber
    [NumberField.IsTotallyComplex K] [IsPrincipalIdealRing R[K, S]]
    (hζ : (primitiveRoots n K).Nonempty)
    (htame : ∀ v : FinitePlace K, v ∉ S → Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ψ : AddChar (Adeles K) Circle) (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (X : R[K, S]) (hX : X ≠ 0) {φ : KPGaussSeriesCharacter K S n} {σ : ℝ}
    (hφ : φ.HasAbsoluteExponent σ) (T : KPGaussRepresentativeFamily ψ S n X)
    (χ : {χ : HeckeCharacter K // φ.IsHeckeExtension χ})
    {Φ : (Fin 2 → ℂ) → ℂ} {V : Set (Fin 2 → ℂ)}
    (hΦ : IsMeromorphicOn 𝓘(ℂ, Fin 2 → ℂ) Φ V)
    (hcompare : ∀ ν ∈ V, ν ∈ kpRankTwoGaussEisensteinChamber σ →
      Φ ν = kpGaussDirichletSeriesNormTwist hζ ε ψ X φ T χ (kpRankTwoRootGap ν))
    (hregular : ∀ ν, 1 < σ + (kpRankTwoRootGap ν).re →
      kpGaussRootCharacter n χ.val * HeckeCharacter.normPower K ((n : ℂ) * kpRankTwoRootGap ν) ≠
        HeckeCharacter.normPower K 1 →
      ∃ W ∈ 𝓝 ν, ∃ h : (Fin 2 → ℂ) → ℂ, DifferentiableOn ℂ h W ∧ EqOn Φ h (W ∩ V))
    (hbound : ∀ ν, 1 < σ + (kpRankTwoRootGap ν).re →
      kpGaussRootCharacter n χ.val * HeckeCharacter.normPower K ((n : ℂ) * kpRankTwoRootGap ν) =
        HeckeCharacter.normPower K 1 →
      ∃ C : ℝ, ∀ᶠ x in 𝓝[V] ν, ‖(kpRankTwoRootGap x - kpRankTwoRootGap ν) * Φ x‖ ≤ C) :
    ∃ F : ℂ → ℂ, MeromorphicNFOn F univ ∧
      (∀ s, (3 : ℝ) / 2 < σ + s.re → F s = kpGaussDirichletSeriesNormTwist hζ ε ψ X φ T χ s) ∧
      ∀ s, 1 < σ + s.re →
        (-1 : WithTop ℤ) ≤ meromorphicOrderAt F s ∧
        (meromorphicOrderAt F s < 0 →
          ∀ a : KPGaussLocalPowerGroup K S n,
            (φ.localCharacter a : ℂ) * kpGaussLocalNormTwist a s =
              kpGaussLocalNormTwist a (1 + 1 / (n : ℂ))) := by
  refine exists_kpGaussNormLineContinuation_of_comparison hζ htame ε hε ψ hψ X hX hφ T χ
    hΦ ?_ hregular hbound
  let O := {ν : Fin 2 → ℂ | (3 : ℝ) / 2 < σ + (kpRankTwoRootGap ν).re}
  let W := kpRankTwoGaussEisensteinChamber σ
  let g := fun ν => kpGaussDirichletSeriesNormTwist hζ ε ψ X φ T χ (kpRankTwoRootGap ν)
  have hc : Continuous (fun ν => σ + (kpRankTwoRootGap ν).re) :=
    continuous_const.add
      (Complex.continuous_re.comp kpRankTwoRootGap.toContinuousLinearMap.continuous)
  have hO : IsOpen O := isOpen_lt continuous_const hc
  have hW : IsOpen W := isOpen_lt continuous_const hc
  have hWO : W ⊆ O := fun _ h => (by norm_num : (3 : ℝ) / 2 < 2).trans h
  have hpre : O = (kpRankTwoRootGap.restrictScalars ℝ) ⁻¹'
      {z : ℂ | (3 : ℝ) / 2 - σ < z.re} := by
    ext ν
    change (3 : ℝ) / 2 < σ + (kpRankTwoRootGap ν).re ↔
      (3 : ℝ) / 2 - σ < (kpRankTwoRootGap ν).re
    rw [sub_lt_iff_lt_add, add_comm σ]
  have hconv : Convex ℝ O := by
    rw [hpre]
    exact (convex_halfSpace_re_gt ((3 : ℝ) / 2 - σ)).linear_preimage
      (kpRankTwoRootGap.restrictScalars ℝ)
  have hne : W.Nonempty := by
    refine ⟨Pi.single 0 ((3 - σ : ℝ) : ℂ), ?_⟩
    change (2 : ℝ) < σ + (kpRankTwoRootGap (Pi.single 0 ((3 - σ : ℝ) : ℂ))).re
    simpa [kpRankTwoRootGap] using (show (2 : ℝ) < σ + (3 - σ) by linarith)
  have hg : DifferentiableOn ℂ g O := by
    intro ν hν
    exact ((analyticAt_kpGaussDirichletSeriesNormTwist hζ htame ε hε ψ hψ X hX hφ T χ hν
      ).differentiableAt.comp ν
        kpRankTwoRootGap.toContinuousLinearMap.differentiableAt).differentiableWithinAt
  have heq : EqOn Φ g (O ∩ V) := eqOn_of_meromorphic_of_eqOn_open hΦ hO hconv.isPreconnected
    hg hW hWO hne (fun ν hν => hcompare ν hν.2 hν.1)
  exact fun ν hν hνO => heq ⟨hνO, hν⟩

end Langlands.KazhdanPatterson
