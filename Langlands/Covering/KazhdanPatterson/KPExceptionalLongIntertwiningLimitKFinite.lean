import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwiningLimit
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningKFiniteStatement

namespace Langlands.KazhdanPatterson

open Langlands.Covering.CentralCover (IsInfiniteSubgroupFinite)
open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- Existence of the normalized long limit on compact-finite sections from the corresponding
normalized intertwining holomorphy. -/
def KPExceptionalLongIntertwiningLimitKFinite : Prop :=
  KPNormalizedIntertwiningHolomorphyKFiniteProperties D c hOpen hπ hA σ hσ ε →
  IsCovolumeOneAdeleHaar μ →
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    let S := {f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω |
      IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f}
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    IsKPAdelicExceptionalCharacter D c ω →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (Iw : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ S,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
            IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
            letI := D.adelicTopology
            borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
                Fin.revPerm (F ν) g =
              borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g) →
      (∀ f ∈ S, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Iw ν f g) U) →
      ∃ Ĩ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
        IsKPExceptionalResidue D S Λ Iw U Ĩ

theorem kpExceptionalLongIntertwiningLimitKFinite :
    KPExceptionalLongIntertwiningLimitKFinite D c hOpen hπ hA σ hσ ε μ := by
  intro hNIH hμ ω l S hEis hl hω χ hχ Λ hΛ Iw U hIw hmer
  refine ⟨fun f g => limUnder
      (𝓝[{ν | ν ∈ U ∧ ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}] 0)
      (fun ν : Fin r → ℂ =>
        (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
          Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹ * Iw ν f g),
    fun f hf g => tendsto_nhds_limUnder ?_⟩
  have hrev : ∀ ν : Fin r → ℂ,
      (fun i => ν ((Fin.revPerm : Equiv.Perm (Fin r))⁻¹ i)) = fun i => ν (Fin.rev i) := by
    intro ν
    funext i
    simp [Equiv.Perm.inv_def, Fin.revPerm_symm]
  have hcham : ∀ i j : Fin r, i < j →
      l j + ((0 : Fin r → ℂ) j).re ≤ l i + ((0 : Fin r → ℂ) i).re := by
    intro i j hij
    have h := hω.natCast_mul_sub_eq hl hij.le
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have hji : (i.val : ℝ) < j.val := by exact_mod_cast hij
    simp only [Pi.zero_apply, Complex.zero_re, add_zero]
    by_contra hlt
    push Not at hlt
    have := mul_neg_of_pos_of_neg hn (by linarith : l i - l j < 0)
    linarith
  obtain ⟨W, hW, hWh⟩ := hNIH μ hμ ω l hEis hl χ hχ Λ hΛ Fin.revPerm f hf
    (fun ν g => Iw ν f g) U (fun g => hmer f hf g)
    (fun ν hν F hF g t ht => by
      have := hIw ν hν f hf F hF g t ht
      rwa [← hrev] at this) 0 hcham
  obtain ⟨h, hh, hid⟩ := hWh g
  have hfilter : (Finset.univ.filter (fun p : Fin r × Fin r =>
      p.1 < p.2 ∧ (Fin.revPerm : Equiv.Perm (Fin r)) p.2 < Fin.revPerm p.1)) =
      Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2) := by
    refine Finset.filter_congr fun p _ => ?_
    simp [Fin.rev_lt_rev]
  rw [hfilter] at hid
  have hm := hmer f hf g
  have hIc : ContinuousOn (fun ν => Iw ν f g) U := by
    have := (hm.2.2.1 (ContinuousLinearMap.id ℂ ℂ)).continuousOn
    simpa using this
  refine exists_tendsto_inv_prod_mul_of_eq_mul (fun i j hij => (hΛ i j hij).1)
    (fun i j hij a => (hΛ i j hij).not_eventually_eq_zero a)
    (fun i j hij => hω.exists_analyticAt_inv_completedLFunction hl hij (hχ i j hij) (hΛ i j hij))
    (fun i j hij => ?_) hm.1 hIc hW hh.continuousOn hid
  have hβ := HeckeEulerProduct.norm_finiteComponent_uniformizer_of_norm_onIdeles
    (hω.norm_rootCharacter hl hij (hχ i j hij))
  refine (hΛ i j hij).exists_analyticAt_inv_eq hβ ?_
  have hji : (i.val : ℝ) < j.val := by exact_mod_cast hij
  simp only [Complex.one_re]
  linarith

end Cover

end Langlands.KazhdanPatterson

