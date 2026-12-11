import Langlands.Analysis.Meromorphic.RootFactorization
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussStrongChamber

/-! # Rebasing the rank-two Gauss comparison -/

noncomputable section

set_option autoImplicit false

open Filter Set Topology
open Langlands.Analysis.Meromorphic Langlands.Global
open scoped Manifold NumberField

namespace Langlands.KazhdanPatterson

universe u

variable {K : Type u} [Field K] [NumberField K]
variable {S : Finset (FinitePlace K)} {n : ℕ} [NeZero n]

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K
local notation "P" => Fin 2 → ℂ

/-- Twisting both the Gauss character and its Hecke extension translates the
spectral variable of the normalized series. -/
theorem kpGaussDirichletSeriesNormTwist_rebase
    (hζ : (primitiveRoots n K).Nonempty) (ε : rootsOfUnity n K →* ℂˣ)
    (ψ : AddChar (Adeles K) Circle) (X : R[K, S]) (φ : KPGaussSeriesCharacter K S n)
    (T : KPGaussRepresentativeFamily ψ S n X)
    (χ : {χ : HeckeCharacter K // φ.IsHeckeExtension χ}) (s t : ℂ) :
    kpGaussDirichletSeriesNormTwist hζ ε ψ X (φ.normTwist s) T
        (φ.twistedHeckeExtension χ s) t =
      kpGaussDirichletSeriesNormTwist hζ ε ψ X φ T χ (s + t) := by
  have hInv : (HeckeCharacter.normPower K (-(n : ℂ) * s))⁻¹ =
      HeckeCharacter.normPower K ((n : ℂ) * s) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← HeckeCharacter.normPower_add, neg_mul, neg_add_cancel, HeckeCharacter.normPower_zero]
  have hχ : (φ.twistedHeckeExtension χ s).val⁻¹ =
      χ.val⁻¹ * HeckeCharacter.normPower K ((n : ℂ) * s) := by
    apply ContinuousMonoidHom.ext
    intro x
    have hInvx := congrArg (fun η : HeckeCharacter K => η x) hInv
    change (HeckeCharacter.normPower K (-(n : ℂ) * s) x)⁻¹ =
      HeckeCharacter.normPower K ((n : ℂ) * s) x at hInvx
    change (χ.val x * HeckeCharacter.normPower K (-(n : ℂ) * s) x)⁻¹ =
      (χ.val x)⁻¹ * HeckeCharacter.normPower K ((n : ℂ) * s) x
    rw [mul_inv_rev, hInvx, mul_comm]
  simp only [kpGaussDirichletSeriesNormTwist, kpGaussDirichletTerm_normTwist, hχ,
    kpGaussFiniteHeckeLFunction_mul_normPower]
  congr 1
  · congr 1
    funext c
    rw [mul_assoc]
    congr 1
    simp only [kpGaussLocalNormTwist, neg_add, add_mul, Complex.exp_add]
  · congr 1
    ring

/-- A normalized meromorphic Whittaker comparison with the Gauss norm series
on the Eisenstein convergence chamber, together with control at the base
parameter in the positive chamber. -/
def HasKPRankTwoGaussLocalComparison (G : ℂ → ℂ) (σ : ℝ) (exceptional : Prop) : Prop :=
  ∃ (Φ : P → ℂ) (V : Set P), IsMeromorphicOn 𝓘(ℂ, P) Φ V ∧
    (∀ ν ∈ V, ν ∈ kpRankTwoGaussEisensteinChamber σ → Φ ν = G (kpRankTwoRootGap ν)) ∧
    (1 < σ → ¬exceptional →
      ∃ W ∈ 𝓝 (0 : P), ∃ g : P → ℂ, DifferentiableOn ℂ g W ∧ EqOn Φ g (W ∩ V)) ∧
    (1 < σ → exceptional →
      ∃ C : ℝ, ∀ᶠ ν in 𝓝[V] (0 : P), ‖kpRankTwoRootGap ν * Φ ν‖ ≤ C)

private theorem gaussComparison_eqOn_sub
    {G : ℂ → ℂ} {σ : ℝ} {a : P} {Φ Ψ : P → ℂ} {V U : Set P}
    (hΦ : IsMeromorphicOn 𝓘(ℂ, P) Φ V) (hΨ : IsMeromorphicOn 𝓘(ℂ, P) Ψ U)
    (hcompare : ∀ ν ∈ V, ν ∈ kpRankTwoGaussEisensteinChamber σ →
      Φ ν = G (kpRankTwoRootGap ν))
    (hrebase : ∀ ν ∈ U, ν ∈ kpRankTwoGaussEisensteinChamber (σ + (kpRankTwoRootGap a).re) →
      Ψ ν = G (kpRankTwoRootGap a + kpRankTwoRootGap ν)) :
    EqOn Φ (fun ν => Ψ (ν - a)) (V ∩ (fun ν => ν - a) ⁻¹' U) := by
  let W := kpRankTwoGaussEisensteinChamber σ
  have hW : IsOpen W := isOpen_lt continuous_const
    (continuous_const.add
      (Complex.continuous_re.comp kpRankTwoRootGap.toContinuousLinearMap.continuous))
  have hne : W.Nonempty := by
    refine ⟨Pi.single 0 ((3 - σ : ℝ) : ℂ), ?_⟩
    change (2 : ℝ) < σ + (kpRankTwoRootGap (Pi.single 0 ((3 - σ : ℝ) : ℂ))).re
    simpa [kpRankTwoRootGap] using (show (2 : ℝ) < σ + (3 - σ) by linarith)
  have hΨ' : IsMeromorphicOn 𝓘(ℂ, P) (fun ν => Ψ (ν - a)) ((fun ν => ν - a) ⁻¹' U) := by
    simpa only [sub_eq_add_neg] using hΨ.comp_add_const (-a)
  refine hΦ.eqOn_of_eqOn_open hΨ' hW hne fun ν hν => ?_
  have hchamber : ν - a ∈ kpRankTwoGaussEisensteinChamber (σ + (kpRankTwoRootGap a).re) := by
    have hν' : (2 : ℝ) < σ + (kpRankTwoRootGap ν).re := hν.1
    change (2 : ℝ) < σ + (kpRankTwoRootGap a).re + (kpRankTwoRootGap (ν - a)).re
    rw [map_sub, Complex.sub_re]
    linarith
  rw [hcompare ν hν.2.1 hν.1]
  change G (kpRankTwoRootGap ν) = Ψ (ν - a)
  rw [hrebase (ν - a) hν.2.2 hchamber, map_sub]
  congr 1
  abel

private theorem kpGaussComparison_regular_of_rebase
    {Φ Ψ : P → ℂ} {V U : Set P} {a : P}
    (hΦ : IsMeromorphicOn 𝓘(ℂ, P) Φ V) (hU : Dense U)
    (heq : EqOn Φ (fun ν => Ψ (ν - a)) (V ∩ (fun ν => ν - a) ⁻¹' U))
    (hreg : ∃ W ∈ 𝓝 (0 : P), ∃ g : P → ℂ, DifferentiableOn ℂ g W ∧ EqOn Ψ g (W ∩ U)) :
    ∃ W ∈ 𝓝 a, ∃ g : P → ℂ, DifferentiableOn ℂ g W ∧ EqOn Φ g (W ∩ V) := by
  obtain ⟨W, hW, g, hg, heg⟩ := hreg
  obtain ⟨O, hOW, hO, h0O⟩ := mem_nhds_iff.mp hW
  let N := (fun ν => ν - a) ⁻¹' O
  have hN : IsOpen N := hO.preimage (continuous_sub_right a)
  have haN : a ∈ N := by simpa [N] using h0O
  have hgN : DifferentiableOn ℂ (fun ν => g (ν - a)) N :=
    (hg.mono hOW).comp (differentiable_id.sub_const a).differentiableOn (mapsTo_preimage _ _)
  have hdense : Dense ((fun ν => ν - a) ⁻¹' U) := by
    simpa only [sub_eq_add_neg, Homeomorph.coe_addRight] using
      hU.preimage (Homeomorph.addRight (-a)).isOpenMap
  have hsmall : EqOn Φ (fun ν => g (ν - a)) ((N ∩ V) ∩ (fun ν => ν - a) ⁻¹' U) :=
    fun ν hν => (heq ⟨hν.1.2, hν.2⟩).trans (heg ⟨hOW hν.1.1, hν.2⟩)
  have hΦc := (isHolomorphicOn_iff_differentiableOn_scalar.mp hΦ.2.2.1).continuousOn
  exact ⟨N, hN.mem_nhds haN, fun ν => g (ν - a), hgN,
    hsmall.of_subset_closure (hΦc.mono inter_subset_right)
      (hgN.continuousOn.mono inter_subset_left) inter_subset_left
      (hdense.open_subset_closure_inter (hN.inter hΦ.1))⟩

private theorem kpGaussComparison_bound_of_rebase
    {Φ Ψ : P → ℂ} {V U : Set P} {a : P}
    (hΦ : IsMeromorphicOn 𝓘(ℂ, P) Φ V) (hU : Dense U)
    (heq : EqOn Φ (fun ν => Ψ (ν - a)) (V ∩ (fun ν => ν - a) ⁻¹' U))
    (hb : ∃ C : ℝ, ∀ᶠ ν in 𝓝[U] (0 : P), ‖kpRankTwoRootGap ν * Ψ ν‖ ≤ C) :
    ∃ C : ℝ, ∀ᶠ ν in 𝓝[V] a, ‖(kpRankTwoRootGap ν - kpRankTwoRootGap a) * Φ ν‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨O, hOC, hO, h0O⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hC)
  let N := (fun ν => ν - a) ⁻¹' O
  let U' := (fun ν => ν - a) ⁻¹' U
  have hN : IsOpen N := hO.preimage (continuous_sub_right a)
  have haN : a ∈ N := by simpa [N] using h0O
  have hU' : Dense U' := by
    simpa only [U', sub_eq_add_neg, Homeomorph.coe_addRight] using
      hU.preimage (Homeomorph.addRight (-a)).isOpenMap
  let f : P → ℝ := fun ν => ‖(kpRankTwoRootGap ν - kpRankTwoRootGap a) * Φ ν‖
  have hf : ContinuousOn f V :=
    (((kpRankTwoRootGap.toContinuousLinearMap.continuous.sub continuous_const).continuousOn).mul
      (isHolomorphicOn_iff_differentiableOn_scalar.mp hΦ.2.2.1).continuousOn).norm
  have hsmall : MapsTo f ((N ∩ V) ∩ U') (Iic C) := by
    intro ν hν
    have h := hOC hν.1.1 hν.2
    change f ν ≤ C
    dsimp only [f]
    rw [← map_sub, heq (show ν ∈ V ∩ U' from ⟨hν.1.2, hν.2⟩)]
    exact h
  refine ⟨C, eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [hN.mem_nhds haN] with ν hνN hνV
  have hcl := hU'.open_subset_closure_inter (hN.inter hΦ.1) ⟨hνN, hνV⟩
  have hlim := ((hf ν hνV).mono (fun x hx => hx.1.2)).mem_closure hcl hsmall
  exact isClosed_Iic.closure_subset hlim

/-- It suffices to control the Whittaker coefficient at the origin for each
norm-twisted input. Meromorphic uniqueness pastes the translated local
comparisons to the comparison for the original character. -/
theorem exists_kpGaussNormLineContinuation_of_rebased_comparison
    [NumberField.IsTotallyComplex K] [IsPrincipalIdealRing R[K, S]]
    (hζ : (primitiveRoots n K).Nonempty)
    (htame : ∀ v : FinitePlace K, v ∉ S → Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ψ : AddChar (Adeles K) Circle) (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (X : R[K, S]) (hX : X ≠ 0) {φ : KPGaussSeriesCharacter K S n} {σ : ℝ}
    (hφ : φ.HasAbsoluteExponent σ) (T : KPGaussRepresentativeFamily ψ S n X)
    (χ : {χ : HeckeCharacter K // φ.IsHeckeExtension χ})
    (hcompare : ∀ s : ℂ, HasKPRankTwoGaussLocalComparison
      (kpGaussDirichletSeriesNormTwist hζ ε ψ X (φ.normTwist s) T (φ.twistedHeckeExtension χ s))
      (σ + s.re)
      (kpGaussRootCharacter n (φ.twistedHeckeExtension χ s).val = HeckeCharacter.normPower K 1)) :
    ∃ F : ℂ → ℂ, MeromorphicNFOn F univ ∧
      (∀ s, (3 : ℝ) / 2 < σ + s.re → F s = kpGaussDirichletSeriesNormTwist hζ ε ψ X φ T χ s) ∧
      ∀ s, 1 < σ + s.re →
        (-1 : WithTop ℤ) ≤ meromorphicOrderAt F s ∧
        (meromorphicOrderAt F s < 0 →
          ∀ a : KPGaussLocalPowerGroup K S n,
            (φ.localCharacter a : ℂ) * kpGaussLocalNormTwist a s =
              kpGaussLocalNormTwist a (1 + 1 / (n : ℂ))) := by
  obtain ⟨Φ, V, hΦ, hΦcomp, _, _⟩ := hcompare 0
  let G := kpGaussDirichletSeriesNormTwist hζ ε ψ X φ T χ
  have hrw (s t : ℂ) :
      kpGaussDirichletSeriesNormTwist hζ ε ψ X (φ.normTwist s) T (φ.twistedHeckeExtension χ s) t =
        G (s + t) := kpGaussDirichletSeriesNormTwist_rebase hζ ε ψ X φ T χ s t
  have hΦcomp' (ν : P) (hν : ν ∈ V) (hch : ν ∈ kpRankTwoGaussEisensteinChamber σ) :
      Φ ν = G (kpRankTwoRootGap ν) := by
    rw [hΦcomp ν hν (by simpa using hch), hrw, zero_add]
  have hrebase (ν₀ : P) :
      ∃ Ψ U, Dense U ∧ EqOn Φ (fun ν => Ψ (ν - ν₀)) (V ∩ (fun ν => ν - ν₀) ⁻¹' U) ∧
        (1 < σ + (kpRankTwoRootGap ν₀).re →
          kpGaussRootCharacter n χ.val *
              HeckeCharacter.normPower K ((n : ℂ) * kpRankTwoRootGap ν₀) ≠
            HeckeCharacter.normPower K 1 →
          ∃ W ∈ 𝓝 (0 : P), ∃ g : P → ℂ, DifferentiableOn ℂ g W ∧ EqOn Ψ g (W ∩ U)) ∧
        (1 < σ + (kpRankTwoRootGap ν₀).re →
          kpGaussRootCharacter n χ.val *
              HeckeCharacter.normPower K ((n : ℂ) * kpRankTwoRootGap ν₀) =
            HeckeCharacter.normPower K 1 →
          ∃ C : ℝ, ∀ᶠ ν in 𝓝[U] (0 : P), ‖kpRankTwoRootGap ν * Ψ ν‖ ≤ C) := by
    obtain ⟨Ψ, U, hΨ, hΨcomp, hreg, hbound⟩ := hcompare (kpRankTwoRootGap ν₀)
    have hroot :
        kpGaussRootCharacter n (φ.twistedHeckeExtension χ (kpRankTwoRootGap ν₀)).val =
          kpGaussRootCharacter n χ.val *
            HeckeCharacter.normPower K ((n : ℂ) * kpRankTwoRootGap ν₀) :=
      kpGaussRootCharacter_twist χ.val (kpRankTwoRootGap ν₀)
    refine ⟨Ψ, U, hΨ.2.1, gaussComparison_eqOn_sub hΦ hΨ hΦcomp' ?_, ?_, ?_⟩
    · intro ν hν hch
      rw [hΨcomp ν hν hch, hrw]
    · simpa only [hroot] using hreg
    · simpa only [hroot] using hbound
  refine exists_kpGaussNormLineContinuation_of_strong_chamber hζ htame ε hε ψ hψ X hX hφ T χ
    hΦ hΦcomp' ?_ ?_
  · intro ν hν hroot
    obtain ⟨Ψ, U, hU, heq, hreg, _⟩ := hrebase ν
    exact kpGaussComparison_regular_of_rebase hΦ hU heq (hreg hν hroot)
  · intro ν hν hroot
    obtain ⟨Ψ, U, hU, heq, _, hbound⟩ := hrebase ν
    exact kpGaussComparison_bound_of_rebase hΦ hU heq (hbound hν hroot)

end Langlands.KazhdanPatterson
