import Langlands.Covering.GenuineArchimedeanChartLift
import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningComposition
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatCenterCharacter
import Langlands.Covering.KazhdanPatterson.KPRealCoveredIntertwiningConvergence
import Langlands.Covering.KazhdanPatterson.KPRealCoveredIntertwiningJetStep
import Langlands.Group.GL.PermutationInversionComposition
import Langlands.Representation.NormalizedIntertwining.Archimedean.WeylGeometry
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Real covered intertwining continuation on compact right-variable jets -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.KazhdanPatterson

open NumberField Set TopologicalSpace _root_.MeasureTheory
open Langlands.Analysis Langlands.Archimedean Langlands.Archimedean.RealBlockRotation
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.HeckeFunctionalEquation Langlands.Global.PrimitiveAdelicHeight
open Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean
open scoped Classical ContDiff Distributions Manifold Matrix.Norms.Operator

attribute [local instance] trivialCoefficientAction

/-- The product of reciprocal real Hecke factors in the input inversion coordinates. -/
def kpRealIntertwiningGammaProduct {r : ℕ} (n : ℕ) (s : Equiv.Perm (Fin r))
    (d : Fin r → Fin r → RealCharacterData) (ν : Fin r → ℂ) : ℂ :=
  ∏ ij ∈ permutationInversions r s,
    (d ij.1 ij.2).lFactor.denominator ((n : ℂ) * (ν ij.1 - ν ij.2))

private theorem kpRealIntertwiningGammaProduct_one {r n : ℕ}
    (d : Fin r → Fin r → RealCharacterData) (ν : Fin r → ℂ) :
    kpRealIntertwiningGammaProduct n 1 d ν = 1 := by
  have h : permutationInversions r (1 : Equiv.Perm (Fin r)) = ∅ := by
    ext ⟨i, j⟩
    simp only [mem_permutationInversions_iff, Equiv.Perm.one_apply, Finset.notMem_empty,
      iff_false]
    exact fun h => lt_asymm h.1 h.2
  simp [kpRealIntertwiningGammaProduct, h]

private theorem kpRealIntertwiningGammaProduct_swap_mul {r n : ℕ} {i j : Fin r}
    (hij : j.val = i.val + 1) {s : Equiv.Perm (Fin r)}
    (hlen : permutationInversionCount r (Equiv.swap i j * s) =
      permutationInversionCount r (Equiv.swap i j) + permutationInversionCount r s)
    (d : Fin r → Fin r → RealCharacterData) (ν : Fin r → ℂ) :
    kpRealIntertwiningGammaProduct n (Equiv.swap i j * s) d ν =
      (d (s.symm i) (s.symm j)).lFactor.denominator ((n : ℂ) * (ν (s.symm i) - ν (s.symm j))) *
        kpRealIntertwiningGammaProduct n s d ν := by
  rw [kpRealIntertwiningGammaProduct, prod_permutationInversions_mul_of_length_additive _ _ hlen,
    permutationInversions_adjacentSwap hij.symm, Finset.prod_singleton, mul_comm]
  rfl

private theorem exists_realAngleCutoff :
    ∃ (Kθ : Compacts ℝ) (ψ : ℝ → ℂ), ContDiff ℝ ∞ ψ ∧
      (∀ θ ∉ Kθ, ψ θ = 0) ∧ ∀ θ ∈ Icc 0 Real.pi, ψ θ = 1 := by
  obtain ⟨ρ, hρ⟩ := (isCompact_Icc (a := 0) (b := Real.pi)).isBounded.subset_ball (0 : ℝ)
  obtain ⟨f, hf, _, hs, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) Metric.isOpen_ball isClosed_Icc hρ
  refine ⟨⟨Metric.closedBall 0 ρ, isCompact_closedBall _ _⟩, fun θ => (f θ : ℂ),
    Complex.ofRealCLM.contDiff.comp hf, ?_, ?_⟩
  · intro θ hθ
    have hfθ : f θ = 0 := by
      by_contra hne
      apply hθ (Metric.ball_subset_closedBall _)
      rw [← hs]
      exact hne
    simp [hfθ]
  · intro θ hθ
    simp [(hone θ).mp hθ]

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) (c : ℤ)
  {v : NumberField.InfinitePlace K} (hv : v.IsReal)
  {σ : RationalGL K (m + 1) →* D.cocycle.Extension}
  [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension]
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)

local notation "r" => (m + 1)
local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "V" => (Fin r → ℂ)
local notation "M" => kpPowerCenterPreimage D c
local notation "Pᵥ" => ArchimedeanPlaceModel.ofIsReal hv
local notation "Jet" => compactTestJetSpace (F := ℂ)

/-- With a smooth orthogonal right chart and a compactly supported weight, the
reciprocal-gamma multiple of each real local intertwiner continues in finite jets
throughout the common root strip. -/
def KPRealCoveredIntertwiningJetContinuationStatement : Prop :=
  have := ‹IsTopologicalGroup D.cocycle.Extension›;
  (primitiveRoots n K).Nonempty → IsCoveringMap p → ∀ (hA : ∀ a : A, a ^ n = 1),
  let W := (Pᵥ).coveredFactor p
  let q := (Pᵥ).coveredFactorProjection p
  let ι := W.subtype
  let hsurj := kpNumberFieldAdelicProjection_surjective D
  let hc := kpNumberFieldAdelicProjection_ker_le_center D
  let hk := kpNumberFieldAdelicProjection_ker_pow D hA
  let L := (glUpperUnipotentSplitting n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℝ) ≠ 0)
    q ((Pᵥ).coveredFactorProjection_surjective p hsurj) ((Pᵥ).coveredFactorProjection_ker_le_center p hc)
    ((Pᵥ).coveredFactorProjection_ker_pow p hk)).default.val
  let I := kpCoveredLocalIntertwiningIntegral volume L ι
  ∀ (ξ : M →* ℂˣ) (l : Fin r → ℝ), IsKPEisensteinExponent D c ξ l →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
    (∀ i j, i < j → IsKPRootPowerHeckeCharacter D c ξ i j (χ i j)) →
    let d i j := realCompletionCharacterData hv ((χ i j).infiniteComponent v)
    ∀ (f : E → ℂ), Continuous f → IsArchimedeanSmooth p f →
    (∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
      (kpEisensteinTwist D c ν ξ) (flatBorelFamily p f ν)) →
    ∀ g₀ : E, (Pᵥ).component (p g₀) ∈ unitaryCompact ℝ r →
    ∀ (s : Equiv.Perm (Fin r)) (b : W), q b = (permutation r ℝ s)⁻¹ →
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
    ∀ (Kx : Compacts X) (qx : ℕ) (B : X → W) (η : X → ℂ),
      Continuous B →
      ContMDiff 𝓘(ℝ, X) (matrixModel ℝ r) ∞ (fun x => q (B x)) →
      (∀ x, q (B x) ∈ unitaryCompact ℝ r) →
      ContDiff ℝ ∞ η → (∀ x ∉ Kx, η x = 0) →
      ∃ J : V → Jet Kx qx,
        DifferentiableOn ℂ J {ν | ∀ i j : Fin r, i < j →
          (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1} ∧
        ∀ ν : V, (∀ i j : Fin r, i < j → l j + (ν j).re < l i + (ν i).re) →
          ∀ x, compactTestJetEval Kx qx x (J ν) =
            kpRealIntertwiningGammaProduct n s d ν *
              (η x * I s b (flatBorelFamily p f ν) (ι (B x) * g₀))

theorem kpRealCoveredIntertwiningJetContinuation :
    KPRealCoveredIntertwiningJetContinuationStatement D c hv U := by
  intro hζ hp hA W q ι hsurj hc hk L I ξ l hl χ hχ d f hfc hf hind g₀ hg₀
  let P := (Pᵥ)
  let S : Set V := {ν | ∀ i j : Fin r, i < j →
    (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1}
  let Dom (ν : V) := ∀ i j : Fin r, i < j → l j + (ν j).re < l i + (ν i).re
  let F := flatBorelFamily p f
  let Γ := fun s : Equiv.Perm (Fin r) => kpRealIntertwiningGammaProduct n s d
  let hq : Function.Surjective q := P.coveredFactorProjection_surjective p hsurj
  have hι (b : W) : p (ι b) = P.inclusion r (q b) :=
    (P.inclusion_coveredFactorProjection p b).symm
  have hconv (ν : V) (hν : Dom ν) :=
    kpRealCoveredIntertwiningConvergence D c hv U hp.isLocalHomeomorph hA _
      (fun i => l i + (ν i).re) (hl.twist D c ν) hν (F ν)
      (continuous_flatBorelFamily_apply hp.isLocalHomeomorph.continuous hfc ν) (hind ν)
  suffices h : ∀ a (s : Equiv.Perm (Fin r)), permutationInversionCount r s = a →
      ∀ (b : W), q b = (permutation r ℝ s)⁻¹ →
      ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
      ∀ (Kx : Compacts X) (qx : ℕ) (B : X → W) (η : X → ℂ),
        Continuous B →
        ContMDiff 𝓘(ℝ, X) (matrixModel ℝ r) ∞ (fun x => q (B x)) →
        (∀ x, q (B x) ∈ unitaryCompact ℝ r) →
        ContDiff ℝ ∞ η → (∀ x ∉ Kx, η x = 0) →
        ∃ J : V → Jet Kx qx, DifferentiableOn ℂ J S ∧
          ∀ ν : V, Dom ν → ∀ x, compactTestJetEval Kx qx x (J ν) =
            Γ s ν * (η x * I s b (F ν) (ι (B x) * g₀)) from fun s => h _ s rfl
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro s ha b hb X _ _ Kx qx B η hB hQ hK hη hη₀
  by_cases hs : s = 1
  · subst s
    have hb₀ : q b = 1 := by simpa only [map_one, inv_one] using hb
    have hprofile : ContDiff ℝ ∞ (fun x => f (ι b * (ι (B x) * g₀))) := by
      rw [← contDiffOn_univ]
      have hproj (x : X) (_ : x ∈ univ) :
          p (ι (B x)) = AdelicGL.ofInfinite K r
            ((archimedeanGLCoordinates K r).symm (P.mixedInclusion r (q (B x)))) :=
        hι (B x)
      have hsm := (hf.rightTranslation g₀).contDiffOn_comp_archimedeanLift
        isOpen_univ (P.contMDiff_mixedInclusion.comp hQ).contMDiffOn
        (continuous_subtype_val.comp hB).continuousOn hproj (ι b)
      change ContDiffOn ℝ ∞ (fun x => f ((ι b * ι (B x)) * g₀)) univ at hsm
      simpa only [mul_assoc] using hsm
    let T : 𝓓^{(qx : ℕ∞)}_{Kx}(X, ℂ) :=
      ⟨fun x => η x * f (ι b * (ι (B x) * g₀)),
        (hη.mul hprofile).of_le (WithTop.coe_le_coe.mpr le_top),
        fun x hx => by
          change η x * f (ι b * (ι (B x) * g₀)) = 0
          rw [hη₀ x hx, zero_mul]⟩
    let H ν := borelIwasawaHeightCharacter ν (p g₀)
    have hHD : Differentiable ℂ H := by
      simp_rw [H, borelIwasawaHeightCharacter_eq_borelHeightCharacter _
        (exists_isBorelIwasawaDiagonal (p g₀)).choose_spec]
      exact differentiable_borelHeightCharacter _
    refine ⟨fun ν => H ν • compactTestJet Kx qx T, hHD.differentiableOn.smul
      (differentiableOn_const _), fun ν _ x => ?_⟩
    have hproj : p (ι b * (ι (B x) * g₀)) = P.inclusion r (q (B x)) * p g₀ := by
      rw [map_mul, map_mul, hι b, hι (B x), hb₀, map_one, one_mul]
    have hH : borelIwasawaHeightCharacter ν (p (ι b * (ι (B x) * g₀))) = H ν := by
      simp only [H, hproj, borelIwasawaHeightCharacter]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      rw [iwasawaNorm_inclusion_mul_of_mem_unitaryCompact (P := P) (hK x) hg₀]
    change compactTestJetEval Kx qx x (H ν • compactTestJet Kx qx T) =
      kpRealIntertwiningGammaProduct n 1 d ν * (η x * I 1 b (F ν) (ι (B x) * g₀))
    rw [map_smul, compactTestJetEval_apply, kpRealIntertwiningGammaProduct_one, one_mul,
      show I 1 b (F ν) (ι (B x) * g₀) = F ν (ι b * (ι (B x) * g₀)) from
        kpCoveredLocalIntertwiningIntegral_one ι L b (F ν) _,
      show F ν (ι b * (ι (B x) * g₀)) =
        borelIwasawaHeightCharacter ν (p (ι b * (ι (B x) * g₀))) * f (ι b * (ι (B x) * g₀)) from
        flatBorelFamily_eq_borelIwasawaHeightCharacter p f ν _, hH]
    exact mul_left_comm _ _ _
  obtain ⟨i, j, hij, t, rfl, hlt, hlen⟩ := exists_simpleReflection_mul hs
  let τ := Equiv.swap i j
  have htij : (t.symm i, t.symm j) ∈ permutationInversions r (τ * t) := by
    rw [(permutationInversions_mul_of_length_additive _ _ hlen).1]
    have hpair : (i, j) ∈ permutationInversions r τ := by
      change (i, j) ∈ permutationInversions r (Equiv.swap i j)
      rw [permutationInversions_adjacentSwap hij.symm]
      exact Finset.mem_singleton_self _
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨(i, j), hpair, rfl⟩))
  have hij' : t.symm i < t.symm j := ((mem_permutationInversions_iff _ _ _).mp htij).1
  obtain ⟨b₁, hb₁⟩ := hq ((permutation r ℝ τ)⁻¹)
  let b₂ := b * b₁⁻¹
  have hb₂ : q b₂ = (permutation r ℝ t)⁻¹ := by
    change q b = (permutation r ℝ (τ * t))⁻¹ at hb
    rw [show q b₂ = q b * (q b₁)⁻¹ from by simp only [b₂, map_mul, map_inv], hb, hb₁,
      map_mul, mul_inv_rev, inv_inv, inv_mul_cancel_right]
  obtain ⟨Kθ, ψ, hψ, hψ₀, hψ₁⟩ := exists_realAngleCutoff
  obtain ⟨k, R, hk, hkq, hRD, hRV⟩ :=
    kpRealCoveredIntertwiningJetStep (X := X) D c hv (χ (t.symm i) (t.symm j)) U hζ hp hA
      t hij hlen b₁ b₂ hb₁ hb₂ ξ (hχ _ _ hij') Kθ Kx qx
  have hkq' (θ : ℝ) : q (k θ) = blockRotation r i θ := hkq θ
  let e := (k (Real.pi / 2))⁻¹ * b₁
  let B' (z : ℝ × X) := k z.1 * (e * B z.2)
  let η' (z : ℝ × X) := ψ z.1 * η z.2
  have hB' : Continuous B' := (hk.comp continuous_fst).mul (continuous_const.mul
    (hB.comp continuous_snd))
  have hQ' : ContMDiff 𝓘(ℝ, ℝ × X) (matrixModel ℝ r) ∞ (fun z => q (B' z)) := by
    simp only [B', map_mul, hkq']
    exact ((contMDiff_blockRotation r i).comp contDiff_fst.contMDiff).mul
      (contMDiff_const.mul (hQ.comp contDiff_snd.contMDiff))
  have he : q e ∈ unitaryCompact ℝ r := by
    rw [show q e = (q (k (Real.pi / 2)))⁻¹ * q b₁ from by simp only [e, map_mul, map_inv],
      hkq', hb₁]
    exact mul_mem (inv_mem (blockRotation_mem_unitaryCompact r i _))
      (inv_mem (permutation_mem_unitaryCompact τ))
  have hK' (z : ℝ × X) : q (B' z) ∈ unitaryCompact ℝ r := by
    simp only [B', map_mul, hkq']
    exact mul_mem (blockRotation_mem_unitaryCompact r i _) (mul_mem he (hK z.2))
  have hη' : ContDiff ℝ ∞ η' := (hψ.comp contDiff_fst).mul (hη.comp contDiff_snd)
  have hη'₀ (z : ℝ × X) (hz : z ∉ Kθ ×ˢ Kx) : η' z = 0 := by
    by_cases hθ : z.1 ∈ Kθ
    · simp [η', hη₀ z.2 (fun hx => hz ⟨hθ, hx⟩)]
    · simp [η', hψ₀ z.1 hθ]
  obtain ⟨J, hJD, hJV⟩ := ih _ (ha ▸ hlt) t rfl b₂ hb₂ (ℝ × X) (Kθ ×ˢ Kx) (2 + qx)
    B' η' hB' hQ' hK' hη' hη'₀
  let δ (ν : V) := (d (t.symm i) (t.symm j)).exponent / (n : ℂ) + (ν (t.symm i) - ν (t.symm j))
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hδr (ν : V) : (δ ν).re =
      (l (t.symm i) + (ν (t.symm i)).re) - (l (t.symm j) + (ν (t.symm j)).re) := by
    dsimp only [δ]
    rw [Complex.add_re, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.sub_re]
    rw [show (d (t.symm i) (t.symm j)).exponent.re = (n : ℝ) * (l (t.symm i) - l (t.symm j)) from
      kpRealRootExponent_re hv _ D c hl hij'.ne (hχ _ _ hij'), mul_div_cancel_left₀ _ hn]
    ring
  have hmap : MapsTo δ S {z : ℂ | -1 < z.re} := by
    intro ν hν
    have hsν := hν _ _ hij'
    change -1 < (δ ν).re
    by_contra! hle
    have hscaled := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) n)
    rw [hδr] at hscaled
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
    linarith
  have hδ : Differentiable ℂ δ :=
    (differentiable_const _).add ((differentiable_apply _).sub (differentiable_apply _))
  refine ⟨fun ν => R (δ ν) (J ν), (hRD.comp hδ.differentiableOn hmap).clm_apply hJD, ?_⟩
  intro ν hν x
  have hνδ : 0 < (δ ν).re := by
    rw [hδr]
    exact sub_pos.mpr (hν _ _ hij')
  let G (x : X) := ι (B x) * g₀
  have hJ (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) (x : X) :
      compactTestJetEval (Kθ ×ˢ Kx) (2 + qx) (θ, x) (J ν) =
        (Γ t ν * η x) * I t b₂ (F ν) (ι (k θ * e) * G x) := by
    rw [hJV ν hν (θ, x)]
    simp only [η', hψ₁ θ hθ, one_mul, B', map_mul, G, mul_assoc]
  have hval := hRV ν (F ν) (hind ν) (hconv ν hν).1 (hconv ν hν).2 hνδ
    G (fun x => Γ t ν * η x) (J ν) hJ x
  change compactTestJetEval Kx qx x (R (δ ν) (J ν)) =
    gammaReal.denominator ((n : ℂ) * δ ν + ((d (t.symm i) (t.symm j)).parity.val : ℂ)) *
      ((Γ t ν * η x) * I (τ * t) (b₂ * b₁) (F ν) (G x)) at hval
  have hb₁₂ : b₂ * b₁ = b := by simp [b₂]
  have hγ :
      gammaReal.denominator ((n : ℂ) * δ ν + ((d (t.symm i) (t.symm j)).parity.val : ℂ)) =
        (d (t.symm i) (t.symm j)).lFactor.denominator ((n : ℂ) * (ν (t.symm i) - ν (t.symm j))) := by
    unfold RealCharacterData.lFactor realTateL
    rw [ReciprocalEntire.denominator_shift]
    congr 1
    dsimp only [δ]
    rw [mul_add, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0)]
    ring
  change compactTestJetEval Kx qx x (R (δ ν) (J ν)) =
    kpRealIntertwiningGammaProduct n (τ * t) d ν * (η x * I (τ * t) b (F ν) (G x))
  rw [hval, hb₁₂, hγ, kpRealIntertwiningGammaProduct_swap_mul hij hlen]
  dsimp only [Γ]
  ring

end Langlands.KazhdanPatterson
