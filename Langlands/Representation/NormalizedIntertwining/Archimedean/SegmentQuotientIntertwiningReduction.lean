import Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationDescent
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientIntertwiningInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedStrictTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedPresentationExistence
import Langlands.Representation.NormalizedIntertwining.Archimedean.EntireDensity

/-! # Reduction of the pointwise comparison for segment quotients -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

section Comparison

variable {N : ℕ} {B C : BlockShape N} {π : Blocks F B} {ρ : Blocks F C}
  {τ : Equiv.Perm (Fin B.length)} {σ : Equiv.Perm (Fin C.length)} {c : Fˣ}
  {p : (Fin B.length → ℂ) → Fin C.length → ℂ}

private theorem value_eq_of_same_normalization
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys c z : ℂ)))
    {ds : Fin B.length → List S.Param}
    (hnum : ∃ t, normalizingNumerator S τ ds t ≠ 0)
    {P R U V : MeromorphicFamily π (permutedBlocks τ π) id (permutedParameter τ)}
    (hU : IsUnnormalizedPresentation (S.selfDualMeasure c) τ π U)
    (hV : IsUnnormalizedPresentation (S.selfDualMeasure c) τ π V)
    (hP : ∀ t, (normalizingNumerator S τ ds t * U.den t) • P.num t =
      (P.den t * normalizingDenominator S τ ds c t) • U.num t)
    (hR : ∀ t, (normalizingNumerator S τ ds t * V.den t) • R.num t =
      (R.den t * normalizingDenominator S τ ds c t) • V.num t)
    {s : Fin B.length → ℂ} (hPs : P.IsRegularAt s) (hRs : R.IsRegularAt s) :
    P.value s = R.value s := by
  have hR' := normalization_cleared_eq_of_unnormalized hε hV hU hR
  let a (t : Fin B.length → ℂ) := normalizingNumerator S τ ds t * U.den t
  have ha : Differentiable ℂ a := (normalizingNumerator_differentiable τ ds).mul U.den_differentiable
  obtain ⟨t, htu, htn⟩ := (dense_ne_zero_of_differentiable U.den_differentiable U.den_ne_zero).exists_mem_open
    (isOpen_ne_fun (normalizingNumerator_differentiable τ ds).continuous continuous_const) hnum
  have hane : ∃ t, a t ≠ 0 := ⟨t, mul_ne_zero htn htu⟩
  have he := P.weighted_num_eq_of_nonempty_open R R.den_differentiable P.den_differentiable
    (V := {t | a t ≠ 0}) (isOpen_ne_fun ha.continuous continuous_const) hane ?_
  · have hs := congrArg (fun P' : InducedMap π s (permutedBlocks τ π) (permutedParameter τ s) =>
        (P.den s * R.den s)⁻¹ • P') (he s)
    unfold MeromorphicFamily.IsRegularAt at hPs hRs
    simpa [MeromorphicFamily.value, smul_smul, mul_inv_rev, mul_assoc, hPs, hRs, mul_comm,
      mul_left_comm] using hs
  · intro t ht
    apply smul_right_injective _ ht
    calc
      a t • (R.den t • P.num t) = R.den t • (a t • P.num t) := smul_comm _ _ _
      _ = R.den t • ((P.den t * normalizingDenominator S τ ds c t) • U.num t) := by
        rw [show a t • P.num t = _ from hP t]
      _ = P.den t • ((R.den t * normalizingDenominator S τ ds c t) • U.num t) := by
        simp only [smul_smul]
        congr 1
        ring
      _ = P.den t • (a t • R.num t) := by rw [show a t • R.num t = _ from hR' t]
      _ = a t • (P.den t • R.num t) := smul_comm _ _ _

private theorem exists_coarse_presentation
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys c z : ℂ)))
    (E₁ : ∀ t, InducedMap π t ρ (p t))
    (E₂ : ∀ t, InducedMap (permutedBlocks τ π) (permutedParameter τ t)
      (permutedBlocks σ ρ) (permutedParameter σ (p t)))
    (e₂ : CompactChart F (permutedShape B τ) →ₗ[ℂ] CompactChart F (permutedShape C σ))
    (hE₂ : ∀ t f, compactRestriction ((E₂ t).1 f) = e₂ (compactRestriction f))
    (hi₂ : ∀ t, Function.Injective (E₂ t).1)
    (hadm : ∀ i, IsAdmissibleGKModule ((permutedBlocks σ ρ) i).gkRep)
    (hU : ∀ U', IsUnnormalizedPresentation (S.selfDualMeasure c) σ ρ U' →
      ∃ U, IsUnnormalizedPresentation (S.selfDualMeasure c) τ π U ∧
        (∀ t, U.den t = U'.den (p t)) ∧
        ∀ t f, (E₂ t).1 ((U.num t).1 f) = (U'.num (p t)).1 ((E₁ t).1 f))
    (ds : Fin B.length → List S.Param) (hnum : ∃ t, normalizingNumerator S τ ds t ≠ 0)
    (hsc : ∀ es, IsBlockParameters S ρ es →
      ∃ u : (Fin B.length → ℂ) → ℂ, Differentiable ℂ u ∧ (∀ t, u t ≠ 0) ∧
        (∀ t, normalizingNumerator S τ ds t = normalizingNumerator S σ es (p t)) ∧
        ∀ t, normalizingDenominator S σ es c (p t) = u t * normalizingDenominator S τ ds c t)
    (Q : MeromorphicFamily π (permutedBlocks σ ρ) id (fun t => permutedParameter σ (p t)))
    {G : MeromorphicFamily ρ (permutedBlocks σ ρ) p (fun t => permutedParameter σ (p t))}
    (hG : IsRestrictedPresentation (IsNormalizedPresentation S c σ ρ) p G)
    (hQ : ∀ t f, G.den t • (Q.num t).1 f = Q.den t • (G.num t).1 ((E₁ t).1 f)) :
    ∃ (R U : MeromorphicFamily π (permutedBlocks τ π) id (permutedParameter τ))
      (u : (Fin B.length → ℂ) → ℂ),
      IsUnnormalizedPresentation (S.selfDualMeasure c) τ π U ∧
      (∀ t, (normalizingNumerator S τ ds t * U.den t) • R.num t =
        (R.den t * normalizingDenominator S τ ds c t) • U.num t) ∧
      (∀ t, u t ≠ 0) ∧
      (∀ t, R.den t = Q.den t * u t) ∧
      ∀ t f, (E₂ t).1 ((R.num t).1 f) = (Q.num t).1 f := by
  obtain ⟨P, ⟨es, U', hes, hU', hnorm⟩, hp, hdP, hPG⟩ := hG
  obtain ⟨U, hU, hden, hcomm⟩ := hU U' hU'
  obtain ⟨u, hdu, hu, hN, hD⟩ := hsc es hes
  let a (t : Fin B.length → ℂ) := normalizingNumerator S τ ds t * U.den t
  let b := normalizingDenominator S τ ds c
  have hda : Differentiable ℂ a := (normalizingNumerator_differentiable τ ds).mul U.den_differentiable
  have hdb : Differentiable ℂ b := normalizingDenominator_differentiable τ ds c hε
  have hdU := dense_ne_zero_of_differentiable U.den_differentiable U.den_ne_zero
  obtain ⟨t, htu, htn⟩ := hdU.exists_mem_open
    (isOpen_ne_fun (normalizingNumerator_differentiable τ ds).continuous continuous_const) hnum
  have hda' := dense_ne_zero_of_differentiable hda ⟨t, mul_ne_zero htn htu⟩
  let V : Set (Fin B.length → ℂ) :=
    {t | P.den (p t) ≠ 0} ∩ ({t | G.den t ≠ 0} ∩ {t | a t ≠ 0})
  have hoP : IsOpen {t | P.den (p t) ≠ 0} :=
    isOpen_ne_fun (P.den_differentiable.continuous.comp hp) continuous_const
  have hoG : IsOpen {t | G.den t ≠ 0} :=
    isOpen_ne_fun G.den_differentiable.continuous continuous_const
  have ho : IsOpen V := hoP.inter (hoG.inter (isOpen_ne_fun hda.continuous continuous_const))
  have hdG := dense_ne_zero_of_differentiable G.den_differentiable G.den_ne_zero
  have hV : V.Nonempty := (hdP.inter_of_isOpen_left (hdG.inter_of_isOpen_left hda' hoG) hoP).nonempty
  have hgeneric (t) (ht : t ∈ V) (f : inducedKFinite π t) :
      a t • (Q.num t).1 f = (Q.den t * (u t * b t)) • (E₂ t).1 ((U.num t).1 f) := by
    have h₁ := hQ t f
    have h₂ : P.den (p t) • (G.num t).1 ((E₁ t).1 f) =
        G.den t • (P.num (p t)).1 ((E₁ t).1 f) :=
      congrArg (fun M : InducedMap ρ (p t) (permutedBlocks σ ρ) (permutedParameter σ (p t)) =>
        M.1 ((E₁ t).1 f)) (hPG t)
    have h₃ : a t • (P.num (p t)).1 ((E₁ t).1 f) =
        (P.den (p t) * (u t * b t)) • (E₂ t).1 ((U.num t).1 f) := by
      have h := congrArg
        (fun M : InducedMap ρ (p t) (permutedBlocks σ ρ) (permutedParameter σ (p t)) =>
          M.1 ((E₁ t).1 f)) (hnorm (p t))
      change (normalizingNumerator S σ es (p t) * U'.den (p t)) •
          (P.num (p t)).1 ((E₁ t).1 f) =
        (P.den (p t) * normalizingDenominator S σ es c (p t)) •
          (U'.num (p t)).1 ((E₁ t).1 f) at h
      rw [← hN t, ← hden t, hD t, ← hcomm t f] at h
      exact h
    apply smul_right_injective _ (mul_ne_zero ht.1 ht.2.1)
    calc
      (P.den (p t) * G.den t) • (a t • (Q.num t).1 f) =
          (P.den (p t) * a t) • (G.den t • (Q.num t).1 f) := by
        simp only [smul_smul]
        congr 1
        ring
      _ = (P.den (p t) * a t) • (Q.den t • (G.num t).1 ((E₁ t).1 f)) := by rw [h₁]
      _ = (Q.den t * a t) • (P.den (p t) • (G.num t).1 ((E₁ t).1 f)) := by
        simp only [smul_smul]
        congr 1
        ring
      _ = (Q.den t * a t) • (G.den t • (P.num (p t)).1 ((E₁ t).1 f)) := by rw [h₂]
      _ = (Q.den t * G.den t) • (a t • (P.num (p t)).1 ((E₁ t).1 f)) := by
        simp only [smul_smul]
        congr 1
        ring
      _ = (Q.den t * G.den t) •
          ((P.den (p t) * (u t * b t)) • (E₂ t).1 ((U.num t).1 f)) := by rw [h₃]
      _ = (P.den (p t) * G.den t) •
          ((Q.den t * (u t * b t)) • (E₂ t).1 ((U.num t).1 f)) := by
        simp only [smul_smul]
        congr 1
        ring
  have hrange (t) (ht : t ∈ V) : LinearMap.range (Q.num t).1 ≤ LinearMap.range (E₂ t).1 := by
    rintro _ ⟨f, rfl⟩
    refine ⟨((a t)⁻¹ * (Q.den t * (u t * b t))) • (U.num t).1 f, ?_⟩
    rw [map_smul, ← smul_smul, ← hgeneric t ht f]
    exact inv_smul_smul₀ ht.2.2 _
  obtain ⟨R₀, hR₀, hR₁⟩ := Q.exists_factorThrough_embedding hadm E₂ e₂ hE₂ hi₂ ho hV hrange
  let R : MeromorphicFamily π (permutedBlocks τ π) id (permutedParameter τ) :=
    { R₀ with
      den := fun t => Q.den t * u t
      den_differentiable := Q.den_differentiable.mul hdu
      den_ne_zero := by
        obtain ⟨t, ht⟩ := Q.den_ne_zero
        exact ⟨t, mul_ne_zero ht (hu t)⟩ }
  refine ⟨R, U, u, hU, ?_, hu, fun _ => rfl, hR₁⟩
  refine R.weighted_num_eq_of_nonempty_open U hda (R.den_differentiable.mul hdb) ho hV ?_
  intro t ht
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  apply hi₂ t
  change (E₂ t).1 (a t • (R₀.num t).1 f) =
    (E₂ t).1 ((Q.den t * u t * b t) • (U.num t).1 f)
  rw [map_smul, map_smul, hR₁ t f, hgeneric t ht f, mul_assoc]

private theorem pointwise_comparison
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys c z : ℂ)))
    (hparameters : ∃ ds, IsBlockParameters S π ds)
    (hnum : ∀ ds, ∃ t, normalizingNumerator S τ ds t ≠ 0)
    (E E₁ : ∀ t, InducedMap π t ρ (p t))
    (E₂ : ∀ t, InducedMap (permutedBlocks τ π) (permutedParameter τ t)
      (permutedBlocks σ ρ) (permutedParameter σ (p t)))
    (e e₁ : CompactChart F B →ₗ[ℂ] CompactChart F C)
    (e₂ : CompactChart F (permutedShape B τ) →ₗ[ℂ] CompactChart F (permutedShape C σ))
    (hE : ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f))
    (hE₁ : ∀ t f, compactRestriction ((E₁ t).1 f) = e₁ (compactRestriction f))
    (hE₂ : ∀ t f, compactRestriction ((E₂ t).1 f) = e₂ (compactRestriction f))
    (hi : ∀ t, Function.Injective (E t).1)
    (hi₁ : ∀ t, Function.Injective (E₁ t).1)
    (hi₂ : ∀ t, Function.Injective (E₂ t).1)
    {s : Fin B.length → ℂ} (hEq : LinearMap.range (E s).1 = LinearMap.range (E₁ s).1)
    (hadm : ∀ i, IsAdmissibleGKModule ((permutedBlocks σ ρ) i).gkRep)
    (hU : ∀ U', IsUnnormalizedPresentation (S.selfDualMeasure c) σ ρ U' →
      ∃ U, IsUnnormalizedPresentation (S.selfDualMeasure c) τ π U ∧
        (∀ t, U.den t = U'.den (p t)) ∧
        ∀ t f, (E₂ t).1 ((U.num t).1 f) = (U'.num (p t)).1 ((E₁ t).1 f))
    (hsc : ∀ ds es, IsBlockParameters S π ds → IsBlockParameters S ρ es →
      ∃ u : (Fin B.length → ℂ) → ℂ, Differentiable ℂ u ∧ (∀ t, u t ≠ 0) ∧
        (∀ t, normalizingNumerator S τ ds t = normalizingNumerator S σ es (p t)) ∧
        ∀ t, normalizingDenominator S σ es c (p t) = u t * normalizingDenominator S τ ds c t)
    (HN : MeromorphicFamily π (permutedBlocks σ ρ) id
      (fun t => permutedParameter σ (p t)) → Prop)
    (hHN : ∀ Q, HN Q → ∃ G, IsRestrictedPresentation (IsNormalizedPresentation S c σ ρ) p G ∧
      ∀ t f, G.den t • (Q.num t).1 f = Q.den t • (G.num t).1 ((E t).1 f))
    (hhol : IsHolomorphicAt HN s) :
    IsNormalizedHolomorphicAt S c τ π s ∧
      ∀ A Aσ, IsNormalizedValue S c τ π s A → IsValueAt HN s Aσ →
        ∃ (T₁ : InducedMap π s π s)
          (T₂ : InducedMap (permutedBlocks τ π) (permutedParameter τ s)
            (permutedBlocks σ ρ) (permutedParameter σ (p s))),
          Function.Bijective T₁.1 ∧ Function.Injective T₂.1 ∧
            ∀ f, Aσ.1 (T₁.1 f) = T₂.1 (A.1 f) := by
  obtain ⟨T, a, hT, hTa, hTE⟩ := exists_align_embedding E E₁ e e₁ hE hE₁ hi hi₁ hEq
  have htransport
      (Q : MeromorphicFamily π (permutedBlocks σ ρ) id (fun t => permutedParameter σ (p t)))
      (hQ : HN Q) (ds : Fin B.length → List S.Param) (hds : IsBlockParameters S π ds) :
      ∃ (R U : MeromorphicFamily π (permutedBlocks τ π) id (permutedParameter τ))
        (u : (Fin B.length → ℂ) → ℂ),
        IsUnnormalizedPresentation (S.selfDualMeasure c) τ π U ∧
        (∀ t, (normalizingNumerator S τ ds t * U.den t) • R.num t =
          (R.den t * normalizingDenominator S τ ds c t) • U.num t) ∧
        (∀ t, u t ≠ 0) ∧ (∀ t, R.den t = Q.den t * u t) ∧
        ∀ t f, (E₂ t).1 ((R.num t).1 f) = (Q.num t).1 ((T t).1 f) := by
    obtain ⟨G, hG, hQG⟩ := hHN Q hQ
    let Q₀ := Q.precompose_chart T a hTa
    refine exists_coarse_presentation hε E₁ E₂ e₂ hE₂ hi₂ hadm hU ds
      (hnum ds) (fun es hes => hsc ds es hds hes) Q₀ hG ?_
    intro t f
    change G.den t • (Q.num t).1 ((T t).1 f) = Q.den t • (G.num t).1 ((E₁ t).1 f)
    rw [← hTE]
    exact hQG t ((T t).1 f)
  constructor
  · obtain ⟨Q, hQ, hQs⟩ := hhol
    obtain ⟨ds, hds⟩ := hparameters
    obtain ⟨R, U, u, hU', hR, hu, hRden, _⟩ := htransport Q hQ ds hds
    exact ⟨R, ⟨ds, U, hds, hU', hR⟩, by
      change R.den s ≠ 0
      rw [hRden]
      exact mul_ne_zero hQs (hu s)⟩
  · intro A Aσ hA hAσ
    obtain ⟨Q, hQ, hQs, rfl⟩ := hAσ
    obtain ⟨P, ⟨ds, V, hds, hV, hP⟩, hPs, rfl⟩ := hA
    obtain ⟨R, U, u, hU', hR, hu, hRden, hcom⟩ := htransport Q hQ ds hds
    have hRs : R.IsRegularAt s := by
      change R.den s ≠ 0
      rw [hRden]
      exact mul_ne_zero hQs (hu s)
    have hv := value_eq_of_same_normalization hε (hnum ds) hV hU' hP hR hPs hRs
    let T₂ := u s • E₂ s
    refine ⟨T s, T₂, hT s, ?_, ?_⟩
    · intro f g h
      apply hi₂ s
      exact smul_right_injective _ (hu s) h
    · intro f
      rw [hv]
      change (Q.den s)⁻¹ • (Q.num s).1 ((T s).1 f) =
        u s • (E₂ s).1 ((R.den s)⁻¹ • (R.num s).1 f)
      rw [map_smul, hcom, hRden]
      unfold MeromorphicFamily.IsRegularAt at hQs
      simp [smul_smul, mul_inv_rev, hu s]

end Comparison

set_option maxHeartbeats 2000000 in
private theorem segmentQuotientIntertwiningAtPointFor_of
    (hrealize : DiscreteSeriesSegmentRealizationFor F S)
    (hcompare : SegmentQuotientComparisonFor F S)
    (hparameters : ∀ {N : ℕ} {B : BlockShape N} {π : Blocks F B},
      (∀ i, (π i).IsIrreducibleAdmissible) → ∃ ds, IsBlockParameters S π ds)
    (hε : ∀ c xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys c z : ℂ)))
    (hL : ∀ xs ys z, (∀ x ∈ xs, ∀ y ∈ ys, 0 < z.re + S.exponentRe x + S.exponentRe y) →
      (S.pairL xs ys).denominator z ≠ 0) :
    SegmentQuotientIntertwiningAtPointFor F S := by
  intro c m n k π hπ x J hJ τ w' s σ μ S₀ SJ w π' lam' S₂ ρ lam S₃ wρ wlam H₂ H₆
    E hE hi hrange HN hhol
  obtain ⟨e, he⟩ := hE
  obtain ⟨⟨E₁, E₂, e₁, e₂, hE₁, hE₂, hi₁, hi₂, hrange₁, hU⟩, hsc⟩ :=
    hcompare c m n k π hπ x J hJ τ w'
  obtain ⟨P₂, hP₂, hP₂s⟩ := (hrealize c m n k π hπ x J hJ w').1 s
  have hval₂ : IsValueAt H₂ s (P₂.value s) := ⟨P₂, hP₂, hP₂s, rfl⟩
  have hEq := (hrange s _ hval₂).trans (hrange₁ s _ hval₂).symm
  have hadm : ∀ i, IsAdmissibleGKModule ((permutedBlocks (B := S₃) σ wρ) i).gkRep := by
    intro i
    exact (hπ _).1.2
  have hHN
      (Q : MeromorphicFamily (B := SJ) (B' := permutedShape S₃ σ) J
        (permutedBlocks (B := S₃) σ wρ) id (fun t => permutedParameter (B := S₃) σ (wlam t)))
      (hQ : HN Q) :
      ∃ G, H₆ G ∧ ∀ t f, G.den t • (Q.num t).1 f = Q.den t • (G.num t).1 ((E t).1 f) := by
    obtain ⟨G, hG, hQG⟩ := hQ
    exact ⟨G, hG, fun t f => Subtype.ext (hQG t f)⟩
  obtain ⟨hregular, hvalues⟩ := pointwise_comparison (B := SJ) (C := S₃) (π := J) (ρ := wρ)
    (τ := τ) (σ := σ) (c := c) (p := wlam) (hε c)
    (hparameters (B := SJ) (π := J) (fun i => (hJ i).1))
    (exists_normalizingNumerator_ne_zero hL τ) E E₁ E₂ e e₁ e₂ he hE₁ hE₂
    hi hi₁ hi₂ hEq hadm hU hsc HN hHN hhol
  refine ⟨hregular, fun A Aσ hA hAσ => ?_⟩
  obtain ⟨T₁, T₂, hT₁, hT₂, hcomm⟩ := hvalues A Aσ hA hAσ
  exact ⟨T₁.1, T₂.1, T₁.2, hT₁, T₂.2, hT₂, hcomm⟩

/-- The pointwise comparison follows from the segment realization and the two
comparisons of the unnormalized integral and the normalizing factors. -/
theorem segmentQuotientIntertwiningAtPointReduction :
    SegmentQuotientIntertwiningAtPointReductionStatement := by
  rintro ⟨hℝ, hℂ⟩ ⟨hcompℝ, hcompℂ⟩
  exact ⟨segmentQuotientIntertwiningAtPointFor_of hℝ hcompℝ
      (fun h => exists_realBlockParameters h) realPairEpsilon_differentiable
      (fun xs ys z h => realPairLFactorRightHalfPlaneRegularity xs ys z h),
    segmentQuotientIntertwiningAtPointFor_of hℂ hcompℂ
      (fun h => exists_complexBlockParameters h) complexPairEpsilon_differentiable
      (fun xs ys z h => complexPairLFactorRightHalfPlaneRegularity xs ys z h)⟩

end Langlands.NormalizedIntertwining.Archimedean
