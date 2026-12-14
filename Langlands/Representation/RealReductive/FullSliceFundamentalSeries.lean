import Langlands.Representation.RealReductive.BlattnerModelRealization
import Langlands.Representation.RealReductive.IntegralBlattnerConstructionReductionProof
import Langlands.Representation.RealReductive.JacquetWeightTranslationProof
import Langlands.Representation.RealReductive.UnitaryCoinvariantBoundProof
import Langlands.Representation.RealReductive.CoefficientAsymptoticsProof
import Langlands.Representation.RealReductive.StrictCoinvariantSquareIntegrabilityReduction
import Langlands.Representation.Archimedean.HarishChandraRegularCharacterProof

/-! # Regular discrete series from the fundamental series on the original group -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Algebra.HarishChandra UniversalEnvelopingAlgebra JacquetTranslation
open Langlands.Archimedean
open private compact_signs from Langlands.Representation.RealReductive.JacquetTranslationCompact
open private exists_dominant_translation from Langlands.Representation.RealReductive.BlattnerStrictness

universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {lam : 𝔱 →ₗ[ℝ] ℂ}

local notation "K" => R.complexCartanSubalgebra 𝔱

/-- Regular analytically integral forms determining the same positive roots as `lam`. -/
def regularIntegralChamber (S : RealReductiveGroup 𝔸 G) (t : LieSubalgebra ℝ S.lieAlgebra)
    (lam : t →ₗ[ℝ] ℂ) : Set (t →ₗ[ℝ] ℂ) :=
  {ν | S.IsAnalyticallyIntegral t ν ∧ S.IsRegularParameter t ν ∧
    S.positiveRootsOfForm t ν = S.positiveRootsOfForm t lam}

/-- Doubling a regular shifted integral parameter gives an integral point of its chamber. -/
theorem add_self_mem_regularIntegralChamber (ht : R.IsCompactCartan 𝔱)
    (hr : R.IsRegularParameter 𝔱 lam) (hΔ : R.IsPositiveSystem 𝔱 (R.positiveRootsOfForm 𝔱 lam))
    (hs : R.IsAnalyticallyIntegral 𝔱 (lam - rho (R.positiveRootsOfForm 𝔱 lam))) :
    lam + lam ∈ R.regularIntegralChamber 𝔱 lam := by
  have hp (α : 𝔱 →ₗ[ℝ] ℂ) : R.rootPairing 𝔱 (lam + lam) α = 2 * R.rootPairing 𝔱 lam α := by
    rw [two_mul]; rfl
  refine ⟨?_, fun α ha => by rw [hp]; exact mul_ne_zero two_ne_zero (hr α ha), ?_⟩
  · let I := R.analyticallyIntegralForms 𝔱
    have h := I.add_mem (I.add_mem hs hs) (R.isAnalyticallyIntegral_two_rho ht hΔ)
    rw [two_nsmul, sub_add_sub_comm, sub_add_cancel] at h
    exact h
  · ext α
    simp only [positiveRootsOfForm, Set.mem_ofPred_eq, hp, Nat.ofNat_pos, mul_pos_iff_of_pos_left]

private theorem complexCartanForm_sum (a b : 𝔱 →ₗ[ℝ] ℂ) :
    R.complexCartanForm (a + b) = R.complexCartanForm a + R.complexCartanForm b :=
  R.complexCartan_ext (fun y => by simp only [R.complexCartanForm_one, LinearMap.add_apply])

/-- Each coinvariant parameter admits a Cartan identification under which the
split direction is nonnegative on the entire dominant integral cone. -/
def HasDominantJacquetDirections (R : RealReductiveGroup 𝔸 G) (t : LieSubalgebra ℝ R.lieAlgebra)
    (ν : t →ₗ[ℝ] ℂ) (X : GKModule.{u,v,w} R) : Prop :=
  let C := R.complexCartanSubalgebra t
  ∀ (P : ParabolicPair R), P.IsMinimal →
    ∀ a ∈ P.closedPositiveChamber, a ≠ 0 →
    ∀ (H : LieSubalgebra ℂ R.complexLieAlgebra) (hH : IsSplitCartan H)
      (B : WeightBasis H) (A x : H) (Λ : H →ₗ[ℂ] ℂ) (q : Module.Dual ℂ X.Space),
      IsRealRegular H A → P.complexNilradical.toSubmodule ≤ positiveRootSubmodule H A →
      (x : R.complexLieAlgebra) = splitElement P a →
      (∀ y ∈ P.complexNilradical, ⁅(x : R.complexLieAlgebra), y⁆ ∈ P.complexNilradical) →
      B.rho A x = (P.rho a : ℂ) →
      ∀ hC : IsSplitCartan C,
      highestWeightParameterCharacter hH Λ = highestWeightParameterCharacter hC (R.complexCartanForm ν) →
      q ≠ 0 → (∀ E ∈ positiveRootSubmodule H A, ∀ z, q (X.lieAction E z) = 0) →
      (∀ h : H, ∀ z, q (X.lieAction h z) = (Λ + B.rho A) h * q z) →
      ∃ (e : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ R.complexLieAlgebra) (hm : H.map e.toLieHom = C),
        let τ := (e.ofSubalgebras H C hm).toLinearEquiv.dualMap
        τ (R.complexCartanForm ν) = Λ ∧
        (∀ β, highestWeightParameterCharacter hH (τ β) = highestWeightParameterCharacter hC β) ∧
        (∀ (V : Type (max u v)) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
          (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (I : Type) [Fintype I]
          (b : Module.Basis I ℂ V) (η : I → C →ₗ[ℂ] ℂ), (∀ i (y : C), d y (b i) = η i y • b i) →
          ∃ b' : Module.Basis I ℂ V, ∀ i (y : H), d y (b' i) = τ (η i) y • b' i) ∧
        (∀ μ, R.IsDominant t (R.positiveRootsOfForm t ν) μ → R.IsAnalyticallyIntegral t μ →
          0 ≤ (τ (R.complexCartanForm μ) x).re) ∧ 0 < (Λ x).re

variable [ConnectedSpace G]

set_option maxHeartbeats 2400000 in
/-- The fundamental series gives a Blattner model even when only the shifted
parameter is analytically integral. Double the parameter for the chamber and
translation estimates, retaining the original central character. -/
theorem exists_blattnerModel_with_dominantJacquetDirections (ht : R.IsCompactCartan 𝔱)
    (hfund : CompactCartanFundamentalSeriesStatement.{u,v}) (lam : 𝔱 →ₗ[ℝ] ℂ)
    (hp : R.IsHarishChandraParameter 𝔱 lam) (hr : R.IsRegularParameter 𝔱 lam) :
    ∃ X : GKModule.{u,v,max u v} R, R.IsBlattnerModel 𝔱 lam X ∧
      R.HasDominantJacquetDirections 𝔱 lam X := by
  have hI := R.isInnerType_of_connectedSpace
  have hΔ := (compactCartanCharacterData R 𝔱 ht).2.2.2.1 lam hr
  have hsft := R.isAnalyticallyIntegral_sub_rho_positiveRootsOfForm ht
    (compactCartanCharacterData R) (compactCartanRootNegation R) hr hp
  have hlo := R.isCompactCartanDominantIntegralWeight_lowestKTypeWeight hI ht hΔ
    (fun _ h => h.2.le) hsft (fun α _ hα => hr α hα.1)
  obtain ⟨X, hi, hadm, hu, hspec, hs, htr⟩ := hfund 𝔸 G R hI 𝔱 ht lam hr hΔ hsft hlo
  have hfg := X.isFinitelyGenerated_of_isIrreducible hi
  obtain ⟨hint, hreg, hsame⟩ := add_self_mem_regularIntegralChamber ht hr hΔ hsft
  obtain ⟨X₀, hX, hch⟩ := show R.IsPositiveSystem 𝔱 (R.positiveRootsOfForm 𝔱 lam) from hΔ
  let D := -Complex.I • R.complexCartanOne X₀
  have hsign (i : ReflectionRoot K) : (i.root D).im = 0 ∧
      0 < (R.complexCartanForm lam i.coroot).re * (i.root D).re := by
    obtain ⟨h, h'⟩ := compact_signs R ht (lam + lam) hreg hint X₀ hX (hsame.trans hch) i
    rw [complexCartanForm_sum, LinearMap.add_apply, Complex.add_re, add_mul] at h'
    exact ⟨h, by dsimp [D]; linarith⟩
  have hdom (i : ReflectionRoot K) (hi : 0 < (i.root D).re) :
      0 < (R.complexCartanForm lam i.coroot).re := pos_of_mul_pos_left (hsign i).2 hi.le
  have hK := R.isSplitCartan_complexified splitCartanOfReductive 𝔱 ht.1
  have hchar (ν : 𝔱 →ₗ[ℝ] ℂ) : highestWeightParameterCharacter hK (R.complexCartanForm ν) =
      R.compactCartanCentralCharacter ht hΔ ν :=
    (R.cartanSliceParameterCharacter_eq_complex ht.1 ν).symm.trans
      (R.cartanSliceParameterCharacter_compact ht hΔ ν)
  have hscalar (z : R.envelopingCenter) (v : X.Space) : lift ℂ X.lieAction z.val v =
      R.compactCartanCentralCharacter ht hΔ lam z • v := by
    exact (LinearMap.congr_fun (hs z) v).trans (Module.algebraMap_end_apply _ _ _ _ _)
  suffices hDir : R.HasDominantJacquetDirections 𝔱 lam X by
    refine ⟨X, ⟨hi, hadm, hu, ?_, hspec, _,
      R.isInfinitesimalCharacterOfParameter_compactCartanCentralCharacter ht hΔ lam, hs⟩, hDir⟩
    intro P hP f hf hk η hη a ha' ha
    have hfd := GKModule.finiteDimensional_quotient_nilradicalPower_one P X
      (osborneFiniteGeneration 𝔸 G R hI P hP X hadm hfg)
    obtain ⟨H, hH, B, A, x, Λ, q, hA, hn, hx, hnorm, hrho, heval, hχ, hq, hp, hν⟩ :=
      exists_parameter P X a (η a) f hf hk (hη a) _ hscalar
    obtain ⟨_, _, _, _, _, _, hpos⟩ := hDir P hP a ha' ha H hH B A x Λ q hA hn hx
      hnorm hrho hK (hχ.trans (hchar lam).symm) hq hp hν
    rw [← heval, LinearMap.add_apply, Complex.add_re, hrho, Complex.ofReal_re, lt_add_iff_pos_left]
    exact hpos
  intro P hP a ha' ha H hH B A x Λ q hA hn hx hnorm hrho _ hχ' hq hp hν
  have hχ := hχ'.trans (hchar lam)
  obtain ⟨e, hm, hΛ, hτ, hbasis⟩ := exists_jacquet_identification.{max u v} hH hK Λ
    (R.complexCartanForm lam) hχ'
  let j := e.ofSubalgebras H K hm
  let τ := j.toLinearEquiv.dualMap
  let Y := -(j.symm D)
  obtain ⟨hY, hΛdom⟩ := jacquet_opposite_chamber B e hm
    (compact_regular R ht X₀ hX) (R.complexCartanForm lam) hdom
  have hΛ' : τ (R.complexCartanForm lam) = Λ := hΛ
  have hpos : ∀ i : ReflectionRoot H, (i.root Y).re < 0 → 0 ≤ (Λ i.coroot).re := by
    rw [← hΛ']; exact hΛdom
  obtain ⟨T, hT, hform⟩ := exists_direction P ht X₀ hX ha e (j x) (congrArg e hx)
  have hl : (Λ x).re = (lam T).im := by
    have h := hform (lam + lam) hint
    rw [complexCartanForm_sum, LinearMap.add_apply, Complex.add_re, LinearMap.add_apply,
      Complex.add_im] at h
    rw [← hΛ']
    change (R.complexCartanForm lam (j x)).re = _
    linarith
  refine ⟨e, hm, hΛ, hτ, hbasis, ?_⟩
  suffices hcone : ∀ μ, R.IsDominant 𝔱 (R.positiveRootsOfForm 𝔱 lam) μ →
      R.IsAnalyticallyIntegral 𝔱 μ → 0 ≤ (μ T).im by
    refine ⟨fun μ hd hμ => ?_, ?_⟩
    · change 0 ≤ (R.complexCartanForm μ (j x)).re
      rw [hform μ hμ]
      exact hcone μ hd hμ
    rw [hl]
    by_contra! hle
    have hle₂ : ((lam + lam) T).im ≤ 0 := by
      rw [LinearMap.add_apply, Complex.add_im]; exact add_nonpos hle hle
    obtain ⟨α, hα, hnα⟩ := hT
    obtain ⟨μ, hd, hμ, hneg⟩ := exists_dominant_translation ht hint T hle₂ hα hnα (-((lam + lam) T).im)
    rw [hsame] at hd
    simp only [LinearMap.add_apply, Complex.add_im] at hneg
    linarith [hcone μ hd hμ]
  intro β hdβ hβ
  by_contra! hneg
  obtain ⟨n, hn'⟩ := exists_nat_gt ((P.rho a + (lam T).im) / -(β T).im)
  have hn'' := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hn'
  let μ := n • β
  have hμ : R.IsAnalyticallyIntegral 𝔱 μ := (R.analyticallyIntegralForms 𝔱).nsmul_mem hβ n
  have hd : R.IsDominant 𝔱 (R.positiveRootsOfForm 𝔱 lam) μ := by
    intro α hα
    have h := hdβ α hα
    simp only [μ, rootPairing, LinearMap.smul_apply, Complex.smul_im] at h ⊢
    exact nsmul_nonneg h n
  obtain ⟨F, hF, hirr, hhw, hyi, hya, hyu⟩ := htr μ hd hμ
  rw [← hsame] at hhw
  obtain ⟨b, ω, hb, ⟨i, hiω, hmax⟩, -⟩ := compact_weights R ht (lam + lam) hreg hint X₀ hX
    (hsame.trans hch) μ F hirr hhw
  rw [hiω] at hmax
  have hiso := isolated_shift hK D (R.complexCartanForm lam) (fun i => (hsign i).1)
    (fun i => (hsign i).2) b ω hb (R.complexCartanForm μ) hmax
  let m := τ (R.complexCartanForm μ)
  have heq (ν : K →ₗ[ℂ] ℂ) : highestWeightParameterCharacter hH (Λ + τ ν) =
      highestWeightParameterCharacter hK (R.complexCartanForm lam + ν) := by
    rw [← hΛ', ← map_add]; exact hτ _
  have htarget : R.compactCartanCentralCharacter ht hΔ (lam + μ) =
      highestWeightParameterCharacter hH (Λ + m) := by
    rw [← hchar, complexCartanForm_sum]
    exact (heq _).symm
  obtain ⟨b', hb'⟩ := hbasis F.Space F.lieAction _ b ω hb
  have hmin : ∃ k, τ (ω k) = m ∧ ∀ l, (m Y).re ≤ (τ (ω l) Y).re := by
    refine ⟨i, congrArg τ hiω, fun l => ?_⟩
    change (R.complexCartanForm μ (j (-(j.symm D)))).re ≤ (ω l (j (-(j.symm D)))).re
    rw [map_neg, LieEquiv.apply_symm_apply, map_neg, map_neg, Complex.neg_re, Complex.neg_re]
    exact neg_le_neg (hmax l)
  have huniq : ∀ l, highestWeightParameterCharacter hH (Λ + τ (ω l)) =
      highestWeightParameterCharacter hH (Λ + m) → τ (ω l) = m := by
    intro l h
    exact congrArg τ (hiso l ((heq _).symm.trans (h.trans (heq _))))
  have hsc : ∀ (z : R.envelopingCenter) (v : X.Space), lift ℂ X.lieAction z.val v =
      highestWeightParameterCharacter hH Λ z • v := by rw [hχ]; exact hscalar
  obtain ⟨g, hg, hne, hact⟩ := GKModule.exists_jacquetWeight_aligned hI P hP X hadm hfg F
    hH B hA hY hn x hnorm Λ m hpos hsc q hq hp hν b' (fun l => τ (ω l)) hb' hmin huniq
  rw [htarget] at hyi hya hyu
  rw [hx] at hact
  have hbound := GKModule.jacquet_re_nonneg_of_coinvariant_bound unitaryCoinvariantBound _
    hyi hya hyu P hP a ha' g hg hne ((Λ + B.rho A + m) x) hact
  have hm' : (m x).re = (μ T).im := hform μ hμ
  rw [LinearMap.add_apply, LinearMap.add_apply, Complex.add_re, Complex.add_re,
    hrho, Complex.ofReal_re, hl, hm'] at hbound
  simp only [μ, LinearMap.smul_apply, Complex.smul_im] at hbound
  simp only [nsmul_eq_mul] at hbound
  linarith

theorem hasBlattnerModels_of_fundamentalSeries (ht : R.IsCompactCartan 𝔱)
    (hfund : CompactCartanFundamentalSeriesStatement.{u,v}) : R.HasBlattnerModels.{u,v,w} 𝔱 := by
  intro lam hp hr
  obtain ⟨X, hx, _⟩ := exists_blattnerModel_with_dominantJacquetDirections ht hfund lam hp hr
  obtain ⟨W, hw⟩ := GKModule.exists_equivalent_of_finitelyGenerated.{u,v,max u v,w} X
    (X.isFinitelyGenerated_of_isIrreducible hx.1)
  exact ⟨W, hw.isBlattnerModel ht hx⟩

omit [ConnectedSpace G] in
/-- The fundamental series and the compact Cartan trace formula suffice for
regular parameter existence on a full norm-one slice. -/
theorem fullSliceRegularParameterExistence_of_fundamentalSeries (S : RealReductiveGroup 𝔸 G)
    (hfund : CompactCartanFundamentalSeriesStatement.{u,v})
    (htrace : BlattnerCartanTraceStatement.{u,v,w} S) :
    DiscreteSeriesRegularParameterExistenceOnFullSliceStatement.{u,v,w} S := by
  intro hc h₀ μ hμ t ν ht hν hr
  obtain ⟨X, hX⟩ := hasBlattnerModels_of_fundamentalSeries.{u,v,w} ht hfund ν hν hr
  exact hX.exists_discreteSeriesOfParameter
    (strictCoinvariantSquareIntegrability_of_asymptotics coefficientAsymptotics S)
    harishChandraRegularCharacter htrace hc h₀ μ hμ ht hν hr

end Langlands.RealReductive.RealReductiveGroup
