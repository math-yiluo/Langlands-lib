import Langlands.Covering.KazhdanPatterson.KPNormalizedConstantTermReduction
import Langlands.Covering.KazhdanPatterson.KPContinuedConstantTermKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPNormalizedConstantTermHolomorphyKFiniteStatement
import Langlands.Global.Factors.HeckeCompletedLFunctionPoles

/-!
# The normalized constant term on compact-finite sections

The Weyl sum argument of `KPNormalizedConstantTermReduction` uses only one section.
Here the hypotheses on the continuation are imposed only on compact-finite sections,
and the same membership proof supplies the input to each intertwining property.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

section Properties

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

open NormalizedConstantTerm in
open Classical in
/-- The poles of completed Hecke L-functions, the continued Borel constant term, the
L-normalized holomorphy of the continued intertwining integrals and their pairing on the divisors
imply holomorphy of the normalized constant term on compact-finite sections, for a cover given by restricted-product
cocycle data. -/
theorem kpNormalizedConstantTermHolomorphyKFiniteProperties_of_inputs
    (hK0 : HeckeCompletedLFunctionPolesStatement.{u})
    (hSI : KPContinuedConstantTermKFiniteProperties D c hOpen hπ hA σ hσ ε)
    (hGA : KPNormalizedIntertwiningHolomorphyKFiniteProperties D c hOpen hπ hA σ hσ ε)
    (hGB : KPIntertwiningDivisorPairingKFiniteProperties D c hOpen hπ hA σ hσ ε) :
    KPNormalizedConstantTermHolomorphyKFiniteProperties D c hOpen hπ hA σ hσ ε := by
  intro ω l hω hl χ hχ Λ hΛ S Eis U hEis hmero f hf ν₀ hdom hT
  obtain ⟨μ, hμ, M, DM, hMmero, hMcomp, hCTmero, hCT⟩ :=
    hSI ω l hω hl Eis U hEis hmero f hf
  -- the active roots
  let act : Fin r × Fin r → Prop := fun p => ∀ x : Ideles K, ((χ p.1 p.2).onIdeles x : ℂ) *
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (ν₀ p.1 - ν₀ p.2)) = 1
  -- local forms of the completed L-functions at `1 + z(ν₀)` and `z(ν₀)`
  have hdata1 : ∀ p : Fin r × Fin r, ∃ c : ℂ → ℂ, p ∈ posRoots r →
      AnalyticAt ℂ c (1 + (n : ℂ) * (ν₀ p.1 - ν₀ p.2)) ∧
      (act p → c (1 + (n : ℂ) * (ν₀ p.1 - ν₀ p.2)) ≠ 0) ∧
      ∀ᶠ s in 𝓝 (1 + (n : ℂ) * (ν₀ p.1 - ν₀ p.2)), AnalyticAt ℂ (Λ p.1 p.2) s →
        (s - (1 + (n : ℂ) * (ν₀ p.1 - ν₀ p.2))) ^ (if act p then 1 else 0) * Λ p.1 p.2 s =
          c s := by
    intro p
    by_cases hp : p ∈ posRoots r
    · have hlt := mem_posRoots.mp hp
      have hpos : 0 < (n : ℝ) * (l p.1 - l p.2) + 1 + ((n : ℂ) * (ν₀ p.1 - ν₀ p.2)).re := by
        have hre : ((n : ℂ) * (ν₀ p.1 - ν₀ p.2)).re = (n : ℝ) * ((ν₀ p.1).re - (ν₀ p.2).re) := by
          simp [Complex.mul_re]
        rw [hre]
        have h0 := hdom p.1 p.2 hlt
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      obtain ⟨c, h1, h2, h3⟩ := exists_completedLFunction_local hK0 (hΛ p.1 p.2 hlt)
        (1 + (n : ℂ) * (ν₀ p.1 - ν₀ p.2)) (act p) (by
          constructor
          · intro h
            exact Or.inr ((rootCharacter_one_add_eq_norm_iff _ _).mpr h)
          · rintro (h | h)
            · exact absurd h (rootCharacter_one_add_ne_one
                ((hχ p.1 p.2 hlt).norm_onIdeles hl hlt.ne) hpos)
            · exact (rootCharacter_one_add_eq_norm_iff _ _).mp h)
      exact ⟨c, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hp⟩
  have hdata0 : ∀ p : Fin r × Fin r, ∃ c : ℂ → ℂ, p ∈ posRoots r →
      AnalyticAt ℂ c ((n : ℂ) * (ν₀ p.1 - ν₀ p.2)) ∧
      ∀ᶠ s in 𝓝 ((n : ℂ) * (ν₀ p.1 - ν₀ p.2)), AnalyticAt ℂ (Λ p.1 p.2) s →
        (s - (n : ℂ) * (ν₀ p.1 - ν₀ p.2)) ^ (if act p then 1 else 0) * Λ p.1 p.2 s = c s := by
    intro p
    by_cases hp : p ∈ posRoots r
    · have hlt := mem_posRoots.mp hp
      obtain ⟨c, h1, -, h3⟩ := exists_completedLFunction_local hK0 (hΛ p.1 p.2 hlt)
        ((n : ℂ) * (ν₀ p.1 - ν₀ p.2)) (act p) (by
          constructor
          · exact Or.inl
          · rintro (h | h)
            · exact h
            · exact absurd h (hT p.1 p.2 hlt))
      exact ⟨c, fun _ => ⟨h1, h3⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hp⟩
  choose c1 hc1 using hdata1
  choose c0 hc0 using hdata0
  -- the normalization of each continued intertwining integral
  choose Ww hWw hgw using fun w : Equiv.Perm (Fin r) =>
    hGA μ hμ ω l hω hl χ hχ Λ hΛ w f hf (M w) DM (hMmero w)
      (fun ν hν F hF g t ht => hMcomp ν hν F hF w g t ht) ν₀ hdom
  -- the neighbourhood
  have hev : ∀ᶠ ν in 𝓝 ν₀, (∀ w, ν ∈ Ww w) ∧
      (∀ p ∈ posRoots r, AnalyticAt ℂ (c1 p) (1 + (n : ℂ) * (ν p.1 - ν p.2)) ∧
        AnalyticAt ℂ (c0 p) ((n : ℂ) * (ν p.1 - ν p.2)) ∧
        (AnalyticAt ℂ (Λ p.1 p.2) (1 + (n : ℂ) * (ν p.1 - ν p.2)) →
          ((n : ℂ) * ((ν p.1 - ν p.2) - (ν₀ p.1 - ν₀ p.2))) ^ (if act p then 1 else 0) *
            Λ p.1 p.2 (1 + (n : ℂ) * (ν p.1 - ν p.2)) =
              c1 p (1 + (n : ℂ) * (ν p.1 - ν p.2))) ∧
        (AnalyticAt ℂ (Λ p.1 p.2) ((n : ℂ) * (ν p.1 - ν p.2)) →
          ((n : ℂ) * ((ν p.1 - ν p.2) - (ν₀ p.1 - ν₀ p.2))) ^ (if act p then 1 else 0) *
            Λ p.1 p.2 ((n : ℂ) * (ν p.1 - ν p.2)) = c0 p ((n : ℂ) * (ν p.1 - ν p.2)))) ∧
      (∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1) := by
    have h2 : ∀ᶠ ν in 𝓝 ν₀, ∀ p ∈ posRoots r, AnalyticAt ℂ (c1 p) (1 + (n : ℂ) * (ν p.1 - ν p.2)) ∧
        AnalyticAt ℂ (c0 p) ((n : ℂ) * (ν p.1 - ν p.2)) ∧
        (AnalyticAt ℂ (Λ p.1 p.2) (1 + (n : ℂ) * (ν p.1 - ν p.2)) →
          ((n : ℂ) * ((ν p.1 - ν p.2) - (ν₀ p.1 - ν₀ p.2))) ^ (if act p then 1 else 0) *
            Λ p.1 p.2 (1 + (n : ℂ) * (ν p.1 - ν p.2)) =
              c1 p (1 + (n : ℂ) * (ν p.1 - ν p.2))) ∧
        (AnalyticAt ℂ (Λ p.1 p.2) ((n : ℂ) * (ν p.1 - ν p.2)) →
          ((n : ℂ) * ((ν p.1 - ν p.2) - (ν₀ p.1 - ν₀ p.2))) ^ (if act p then 1 else 0) *
            Λ p.1 p.2 ((n : ℂ) * (ν p.1 - ν p.2)) = c0 p ((n : ℂ) * (ν p.1 - ν p.2))) := by
      rw [Filter.eventually_all_finset]
      intro p hp
      obtain ⟨h1a, -, h1c⟩ := hc1 p hp
      obtain ⟨h0a, h0c⟩ := hc0 p hp
      have t1 := (analyticAt_root n p 1 ν₀).continuousAt.tendsto
      have t0 := (analyticAt_root' n p ν₀).continuousAt.tendsto
      filter_upwards [t1.eventually h1a.eventually_analyticAt,
        t0.eventually h0a.eventually_analyticAt, t1.eventually h1c, t0.eventually h0c]
        with ν e1 e0 i1 i0
      refine ⟨e1, e0, fun han => ?_, fun han => ?_⟩
      · have h := i1 han
        have he : 1 + (n : ℂ) * (ν p.1 - ν p.2) - (1 + (n : ℂ) * (ν₀ p.1 - ν₀ p.2)) =
            (n : ℂ) * ((ν p.1 - ν p.2) - (ν₀ p.1 - ν₀ p.2)) := by ring
        rw [← he]
        exact h
      · have h := i0 han
        have he : (n : ℂ) * (ν p.1 - ν p.2) - (n : ℂ) * (ν₀ p.1 - ν₀ p.2) =
            (n : ℂ) * ((ν p.1 - ν p.2) - (ν₀ p.1 - ν₀ p.2)) := by ring
        rw [← he]
        exact h
    have h3 : ∀ᶠ ν in 𝓝 ν₀, ∀ k m : Fin r, k < m →
        (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1 := by
      have hfin : ∀ km : Fin r × Fin r, ∀ᶠ ν in 𝓝 ν₀, km.1 < km.2 →
          (n : ℝ) * ((l km.2 + (ν km.2).re) - (l km.1 + (ν km.1).re)) < 1 := by
        intro km
        by_cases hkm : km.1 < km.2
        · have hcont : ContinuousAt (fun ν : Fin r → ℂ =>
              (n : ℝ) * ((l km.2 + (ν km.2).re) - (l km.1 + (ν km.1).re))) ν₀ := by fun_prop
          have hlt : (n : ℝ) * ((l km.2 + (ν₀ km.2).re) - (l km.1 + (ν₀ km.1).re)) < 1 := by
            have h0 := hdom km.1 km.2 hkm
            have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            nlinarith
          filter_upwards [Filter.Tendsto.eventually_lt_const hlt hcont.tendsto] with ν hν _
          exact hν
        · exact Filter.Eventually.of_forall fun ν h => absurd h hkm
      filter_upwards [Filter.eventually_all.mpr hfin] with ν hν k m hkm
      exact hν (k, m) hkm
    exact (Filter.eventually_all.mpr hWw).and (h2.and h3)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨Metric.ball ν₀ ρ, Metric.ball_mem_nhds ν₀ hρ, fun g => ?_⟩
  choose hw hhw hidw using fun w => hgw w g
  set tg := (exists_isBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g)).choose
  have htg : IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) tg :=
    (exists_isBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g)).choose_spec
  have hDMo : IsOpen DM := (hMmero 1 g).1
  have hDMd : Dense DM := (hMmero 1 g).2.1
  have hUo : IsOpen U := (hCTmero g).1
  have hMcont : ∀ w, ContinuousOn (fun ν => M w ν g) DM := fun w =>
    ((isHolomorphicOn_iff_differentiableOn _ _).mp (hMmero w g).2.2.1).continuousOn
  have hCTcont : ContinuousOn (fun ν => letI := D.adelicTopology
      borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (Eis ν f) g) U :=
    ((isHolomorphicOn_iff_differentiableOn _ _).mp (hCTmero g).2.2.1).continuousOn
  have hN : ∀ w : Equiv.Perm (Fin r),
      Langlands.GeneralLinear.permutationInversions r w ⊆ posRoots r := by
    intro w p hp
    exact mem_posRoots.mpr ((mem_permutationInversions_iff r w p).mp hp).1
  have hht : ∀ w : Equiv.Perm (Fin r),
      Differentiable ℂ (fun ν : Fin r → ℂ => borelHeightCharacter (fun k => ν (w⁻¹ k)) tg) := by
    intro w
    have hlin : Differentiable ℂ (fun ν : Fin r → ℂ => fun k => ν (w⁻¹ k)) :=
      differentiable_pi.mpr fun k => differentiable_apply _
    exact (differentiable_borelHeightCharacter tg).comp hlin
  obtain ⟨h, hh, hfin⟩ := exists_differentiableOn_normalizedWeylSum n (NeZero.ne n) ν₀
    (fun p => Λ p.1 p.2)
    (fun p hp => (hΛ p.1 p.2 (mem_posRoots.mp hp)).1)
    (fun p hp a => (hΛ p.1 p.2 (mem_posRoots.mp hp)).not_eventually_eq_zero a)
    act c1 c0 (Metric.ball ν₀ ρ) Metric.isOpen_ball
    (fun p hp ν hν => ((hball hν).2.1 p hp).1)
    (fun p hp ν hν => ((hball hν).2.1 p hp).2.1)
    (fun p hp ν hν han => ((hball hν).2.1 p hp).2.2.1 han)
    (fun p hp ν hν han => ((hball hν).2.1 p hp).2.2.2 han)
    (fun p hp hp' => (hc1 p hp).2.1 hp')
    (fun w ν => M w ν g) DM hDMo hDMd hMcont
    (fun w => Langlands.GeneralLinear.permutationInversions r w) hN
    hw (fun w => (hhw w).mono fun ν hν => (hball hν).1 w)
    (fun w ν hν han => hidw w ν ⟨(hball hν.1).1 w, hν.2⟩ han)
    (fun w ν => borelHeightCharacter (fun k => ν (w⁻¹ k)) tg) hht
    (fun p hp hact w ν' hν' hH c₁ c₂ hc₁ hc₂ hag₁ hag₂ => by
      have hlt := mem_posRoots.mp hp
      exact hGB μ hμ ω l hω hl p.1 p.2 hlt (χ p.1 p.2) (hχ p.1 p.2 hlt) w f hf
        (M w) (M (w * Equiv.swap p.1 p.2)) DM DM (hMmero w) (hMmero _)
        (fun ν hν F hF g t ht => hMcomp ν hν F hF w g t ht)
        (fun ν hν F hF g t ht => hMcomp ν hν F hF _ g t ht) ν'
        (by rw [hH]; exact hact) (hball hν').2.2 g tg htg c₁ c₂ hc₁ hc₂ hag₁ hag₂)
    U hUo _ hCTcont
    (fun ν hν => by
      rw [hCT ν hν g]
      rfl)
  refine ⟨h, hh, fun ν hν hanν => ?_⟩
  exact hfin ν hν fun p hp => hanν p.1 p.2 (mem_posRoots.mp hp)

end Properties

/-- Reduction of compact-finite holomorphy to the continued expansion, normalization and pairing. -/
def KPNormalizedConstantTermKFiniteReduction : Prop :=
  KPContinuedConstantTermKFiniteStatement.{u} →
  KPNormalizedIntertwiningHolomorphyKFiniteStatement.{u} →
  KPIntertwiningDivisorPairingKFiniteStatement.{u} →
  KPNormalizedConstantTermHolomorphyKFiniteStatement.{u}

/-- The holomorphy of the normalized constant term of the Kazhdan–Patterson Eisenstein series
(`KPNormalizedConstantTermHolomorphyKFiniteStatement`) follows from the poles of completed Hecke
L-functions (`HeckeCompletedLFunctionPolesStatement`), the continued Borel constant term
(`KPContinuedConstantTermKFiniteStatement`), the L-normalized holomorphy of the continued intertwining
integrals (`KPNormalizedIntertwiningHolomorphyKFiniteStatement`) and their pairing on the divisors
`ω_α^n = 1` (`KPIntertwiningDivisorPairingKFiniteStatement`). -/
theorem kpNormalizedConstantTermHolomorphyKFiniteStatement_of_inputs :
    KPNormalizedConstantTermKFiniteReduction.{u} := by
  intro hSI hGA hGB K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  exact kpNormalizedConstantTermHolomorphyKFiniteProperties_of_inputs _ c hOpen hπ _ _ _ ε heckeCompletedLFunctionPoles_proof
    (hSI K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hGA K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hGB K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)

end Langlands.KazhdanPatterson
