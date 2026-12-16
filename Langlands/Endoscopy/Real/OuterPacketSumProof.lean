import Langlands.Endoscopy.Real.OuterPacketSumStatement
import Langlands.Endoscopy.Real.PacketStabilityProof
import Langlands.Endoscopy.Real.StableExtensionFibreProof
import Langlands.Representation.RealReductive.CosetTraceTwistProof
import Langlands.Analysis.OperatorTraceProof

/-! # Equality of the stable coset sum and the full extension sum -/

open MeasureTheory SemidirectProduct Langlands.RealReductive Langlands.Analysis.OperatorIdeals

namespace Langlands.Endoscopy.Real

universe u v w s t i

/-- Scaling the right factor scales the trace. Evaluate the original integral
at the scaled vector to keep both the integrability and the integral formula. -/
private theorem scaledTwistedTrace {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type s} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {σ : G →* (V →L[ℂ] V)} {H : Subgroup G} [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} {f : G → ℂ} {B : V →L[ℂ] V} {c : ℂ}
    (hc : HasTwistedTraceOn σ H μ f B c) (d z : ℂ) :
    HasTwistedTraceOn σ H μ f (d • B) z ↔ z = d * c := by
  obtain ⟨T, hT, rfl, hInt⟩ := hc
  have hscaled : HasTwistedTraceOn σ H μ f (d • B) (d * operatorTrace T) := by
    refine ⟨d • T, isTraceClass_smul d T hT, operatorTrace_smul d T hT, fun x => ?_⟩
    simpa only [smul_apply, map_smul] using hInt (d • x)
  refine ⟨?_, fun h => h.symm ▸ hscaled⟩
  rintro ⟨S, -, rfl, hS⟩
  obtain ⟨U, -, htr, hU⟩ := hscaled
  exact (congrArg operatorTrace (ContinuousLinearMap.ext fun x =>
    (hS x).2.trans (hU x).2.symm)).trans htr

/-- The dual-weighted trace in any labelled representative computes the
unique packet term on the original space. -/
private theorem labelledTrace {G : Type u} [Group G] [TopologicalSpace G]
    {A : Type v} [Group A] [TopologicalSpace A] {φ : A →* MulAut G}
    {C : Type t} [Group C] {q : C →* A} {η : q.ker →* ℂˣ}
    {π : HilbertRepresentation.{u,w} G}
    {R : ComponentExtension q η → HilbertRepresentation.{max u v,s} (G ⋊[φ] A)}
    (h : HasStableExtensionFibre π R) {H : Subgroup G} [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} {f : G → ℂ} (hf : ∃ c, HasTraceOn π.action H μ f c)
    {r : C} {b : ℂ} (hb : HasPacketTerm π R H μ f r b) (ρ : ComponentExtension q η) (z : ℂ) :
    HasTwistedTraceOn ((R ρ).action.comp inl) H μ f
      ((((ρ.val r⁻¹)⁻¹ : ℂˣ) : ℂ) • (R ρ).action (inr (q r)⁻¹)) z ↔ z = b := by
  obtain ⟨P, hP, -⟩ := h.2.1 ρ
  obtain ⟨e, he⟩ := hP.2
  have ht := cosetTraceTwist P (R ρ).action 1 e
    (by intro p x; simp only [MonoidHom.one_apply, Units.val_one, one_smul, he]) H μ f (q r)⁻¹
  simp only [MonoidHom.one_apply, Units.val_one, one_mul, hP.1] at ht
  obtain ⟨c, hc, hR⟩ := ht hf
  have heq : b = (ρ.val r : ℂ) * c :=
    (h.2.2.2 H μ f r hf).unique hb ⟨ρ, P, c, hP, hc, rfl⟩
  rw [map_inv, inv_inv, heq]
  exact scaledTwistedTrace hR _ z

/-- Each stable summand equals the corresponding weighted trace for every
choice of extensions, and every packet index is stable. -/
theorem outerPacketSum : OuterPacketSumStatement.{u,v,w,s,t,i} := by
  intro G _ _ _ A _ _ _ a ha hA φ hc C _ _ q hq I _ η π R hlift H _ _ μ f r hr hf
  subst a
  have stable (k : I) := (packetStability _ ha hA φ q hq (η k) (π k)
    (hlift k).1 (R k) (hlift k).2.2).1
  have fibre (k : I) : HasStableExtensionFibre (π k) (R k) := by
    obtain ⟨hi, hu, hR, hj, -, hm⟩ := hlift k
    exact stableExtensionFibre _ ha hA φ hc q hq (η k) (π k) hi hu (stable k) (R k) hR hj hm
  have terms (k : I) := (fibre k).2.2.2 H μ f r (hf k)
  choose b hb using fun k => (terms k).exists
  have stableSum (z : ℂ) : HasStableCosetSum η π R H μ f r z ↔ z = ∑ k, b k := by
    constructor
    · rintro ⟨S, d, hS, hd, hz⟩
      have hfull : S = Finset.univ := Finset.eq_univ_of_forall fun k => (hS k).mpr (stable k)
      subst S
      refine hz.trans (Finset.sum_congr rfl fun k hk => ?_)
      obtain ⟨ρ, hρ⟩ := hd k hk
      exact (labelledTrace (fibre k) (hf k) (hb k) ρ _).mp hρ
    · intro hz
      refine ⟨Finset.univ, b, fun k => iff_of_true (Finset.mem_univ k) (stable k), ?_, hz⟩
      intro k _
      obtain ⟨ρ⟩ := (fibre k).1
      exact ⟨ρ, (labelledTrace (fibre k) (hf k) (hb k) ρ _).mpr rfl⟩
  refine ⟨⟨_, (stableSum _).mpr rfl, fun z => (stableSum z).mp⟩, fun z => ?_⟩
  rw [stableSum]
  constructor
  · intro hz
    constructor
    · choose ρ P c hp using fun k => hb k
      exact ⟨P, fun k => (hp k).1.1⟩
    · intro P hP
      choose ρ c h using fun k => (fibre k).evaluate (π k) (R k) cosetTraceTwist
        H μ f r (hf k) (hb k) (P k) (hP k)
      exact ⟨ρ, c, fun k => ⟨(h k).1, (h k).2.1⟩,
        hz.trans (Finset.sum_congr rfl fun k _ => (h k).2.2)⟩
  · rintro ⟨⟨P, hP⟩, hall⟩
    obtain ⟨ρ, c, h, hz⟩ := hall P hP
    exact hz.trans (Finset.sum_congr rfl fun k _ =>
      (terms k).unique ⟨ρ k, P k, c k, (h k).1, (h k).2, rfl⟩ (hb k))

end Langlands.Endoscopy.Real
