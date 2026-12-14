import Langlands.Covering.KazhdanPatterson.KPFiniteProductTraceStatement
import Langlands.Covering.KazhdanPatterson.KPCompressedFactorTraceProof

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.HarmonicAnalysis Langlands.TraceFormula.RestrictedTensor
open Langlands.Analysis.OperatorIdeals

private theorem compress_two {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L P g y : E →L[ℂ] E) (a c : ℂ) (hc : P * L = L * P)
    (hg : P * g * P = c • (y * P)) (hy : L * (y * L) = a • L) :
    L * P * (g * (L * P)) = (c * a) • (L * P) := by
  calc
    _ = L * P * (g * (P * L)) := by rw [hc]
    _ = L * (P * g * P) * L := by simp only [mul_assoc]
    _ = c • (L * (y * (P * L))) := by rw [hg, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc]
    _ = c • (L * (y * L) * P) := by rw [hc]; simp only [mul_assoc]
    _ = _ := by rw [hy, smul_mul_assoc, smul_smul]

set_option maxHeartbeats 1500000 in
/-- The finite list trace formula with an independent irreducible occurrence
of the commuting group and an outside level idempotent. -/
theorem kpFiniteProductTrace : KPFiniteProductTraceStatement := by
  intro H G _ _ E F _ _ _ _ _ _ σ π τ hσ hτ ht hu hi j hj hj' S _ _ D _ _ _ _ _ _ _ _ _ μ _ ι
    V _ _ ρ ha hn hc hirr hsep hcomm P hp hpp hps hpv l hdec X Y hx hxp hxy hY f
  have hr (v : S) : ∃ (ψ : Module.Dual ℂ (V v)) (w : V v), ψ w = 1 ∧
      IsSmoothFiniteRank (ρ v) (ψ.smulRight w) := by
    obtain ⟨x, h⟩ := exists_ne_zero_of_isIrreducible (hirr v)
    obtain ⟨K, hK, ψ, w, hr, h1⟩ := exists_rankOne_of_ne_zero (ha v).1 h
    exact ⟨ψ, w, h1, hr.isSmoothFiniteRank hK⟩
  choose ψ w h1 he using hr
  let e := fun v => (ψ v).smulRight (w v)
  let hs := fun v => (ha v).1
  let M := localProd μ π ι hn hc hs l
  let L := M e
  let Q := L ∘L P
  have hl : l.Nodup := Finset.nodup_toList _
  have hC : ∀ p q, p ≠ q → ∀ g h, π (ι p g) ∘L π (ι q h) = π (ι q h) ∘L π (ι p g) :=
    fun p q h g k => (hcomm p q h g k).eq
  have hH (p) {z : Module.End ℂ (V p)} (hz : IsSmoothFiniteRank (ρ p) z) :
      IsHeckeOperator (μ p) (ρ p) (hs p) z :=
    isHeckeOperator_of_isSmoothFiniteRank (μ p) (ha p) (hirr p) hz
  have hcommM (z : ∀ v, Module.End ℂ (V v)) (hz : ∀ v ∈ l, IsSmoothFiniteRank (ρ v) (z v))
      (B : E →L[ℂ] E) (hB : ∀ v g, Commute B (π (ι v g))) : Commute B (M z) :=
    localProd_commute_of_commute μ π ι hn hc hs hsep (fun v hv => hH v (hz v hv)) B
      (fun v _ g => (hB v g).eq)
  have hPL : Commute P L := hcommM e (fun v _ => he v) P hpv
  have hQ : Q ≠ 0 := localProd_comp_ne_zero μ π ι hn hc ha hirr hsep hC hl h1 he P
    (fun p _ g => (hpv p g).eq) hp
  have hleft (z : ∀ v, Module.End ℂ (V v))
      (hz : ∀ p ∈ l, IsSmoothFiniteRank (ρ p) (z p) ∧ e p ∘ₗ z p = z p) :
      L ∘L M z = M z := by
    unfold L M
    rw [localProd_comp_localProd μ π ι hn hc hs hsep hC hl (fun p _ => hH p (he p))
      (fun p hp => hH p (hz p hp).1)]
    exact localProd_congr μ π ι hn hc hs fun p hp => (hz p hp).2
  have hLL : L * L = L := hleft e fun p _ => ⟨he p, by
    ext x; simp [e, h1]⟩
  have hQQ : Q ∘L Q = Q := by
    change L * P * (L * P) = L * P
    rw [← mul_assoc, mul_assoc L P L, hPL.eq, ← mul_assoc, hLL, mul_assoc,
      show P * P = P from hpp]
  have hQσ (h) : Commute Q (σ h) :=
    ((hcommM e (fun v _ => he v) _ (fun v g => hu h (ι v g))).mul_right (hps h).symm).symm
  have hQπ (g) : ∃ c : ℂ, Q ∘L π g ∘L Q = c • Q := by
    obtain ⟨y, c, hg⟩ := hdec g
    exact ⟨_, compress_two L P (π g) _ _ c hPL.eq hg
      (localProd_sandwich μ π ι hn hc hs hsep hC hl (fun v _ => hH v (he v)) y)⟩
  have hXQ : Commute X Q :=
    (hcommM e (fun v _ => he v) _ (fun v g => hx (ι v g))).mul_right hxp
  obtain ⟨hTC, htr⟩ := kpCompressedFactorTrace H G E F σ π τ hσ hτ ht hu hi j hj hj'
    Q hQ hQQ hQσ hQπ X Y hx hXQ hxy hY
  have haux (z : ∀ v, Module.End ℂ (V v))
      (hz : ∀ p ∈ l, IsSmoothFiniteRank (ρ p) (z p) ∧ e p ∘ₗ z p = z p) :
      IsTraceClass (M z ∘L (X ∘L P)) := by
    have hXz : X ∘L M z = M z ∘L X :=
      (hcommM z (fun p hp => (hz p hp).1) X (fun v g => hx (ι v g))).eq
    have hPz : P ∘L M z = M z ∘L P := (hcommM z (fun p hp => (hz p hp).1) P hpv).eq
    rw [← ContinuousLinearMap.comp_assoc, ← hXz, ContinuousLinearMap.comp_assoc]
    apply hTC
    unfold Q
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc P, hPz,
      ContinuousLinearMap.comp_assoc (M z), hpp, ← ContinuousLinearMap.comp_assoc, hleft z hz]
  let y := fun v => Hecke.integratedAction (μ v) (ρ v) (hs v) (f v)
  obtain ⟨htc, ht'⟩ := localProd_trace μ π ι hn hc ha hirr hsep hC
    (fun _ => ContinuousMulEquiv.refl _) (fun v => LinearEquiv.refl ℂ (V v)) (fun _ _ _ => rfl)
    h1 he (y := y) (fun v => Character.finiteRankIntegratedAction (μ v) (ρ v) (ha v) (f v)) l
    (fun v _ => isSmoothFiniteRank_integratedAction (μ v) (hs v) (f v)) (fun _ _ => rfl)
    hl (X ∘L P) (fun v _ z hz => by
      exact localOperator_commute (μ v) π (ι v) hn (hc v) (hs v) (hsep v) (hH v hz) (X ∘L P)
        (fun g => ((hx (ι v g)).mul_left (hpv v g)).eq)) haux
  have hlast : operatorTrace (L ∘L X ∘L P) = operatorTrace Y := by
    have heq : X ∘L L = L ∘L X :=
      (hcommM e (fun v _ => he v) X (fun v g => hx (ι v g))).eq
    rw [← ContinuousLinearMap.comp_assoc, ← heq, ContinuousLinearMap.comp_assoc]
    exact htr
  refine ⟨htc, ht'.trans ?_⟩
  change (l.map fun v => Character.distribution (μ v) (ρ v) (ha v) (f v)).prod *
    operatorTrace (L ∘L X ∘L P) = _
  rw [hlast, show l = (Finset.univ : Finset S).toList from rfl, Finset.prod_map_toList]

end Langlands.KazhdanPatterson
