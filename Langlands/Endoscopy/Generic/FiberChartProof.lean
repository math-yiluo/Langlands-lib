import Langlands.Endoscopy.Generic.FiberChart
import Langlands.Endoscopy.Generic.FiberCentralizersProof
import Langlands.Endoscopy.Generic.TwistedOrbitalDescentProof
import Langlands.Endoscopy.Generic.TwistedIsolationProof
import Langlands.Endoscopy.Weighted.CoverIntegrability

/-! # The measured quotient for a small exponential chart -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis TraceFormula QuotientIntegration Tempered BaseChange
  MulAction NormedSpace HarmonicAnalysis.UnitConjugation

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe g h x a f

namespace FiberChart

private theorem compare {F : Type f} [NontriviallyNormedField F] [IsUltrametricDist F]
    [CharZero F] [ProperSpace F] {A : Type a} [NormedRing A] [NormedAlgebra F A]
    [CompleteSpace A] [FiniteDimensional F A] {H : Type h} [Group H] [TopologicalSpace H]
    {X : Type x} [TopologicalSpace X] [MulAction H X]
    (i : X → A) (ρ : H →* A) (e : OpenPartialHomeomorph X H)
    (hr : Function.Injective ρ) (hi : Function.Injective i)
    (ha : ∀ j v, i (j • v) = ρ j * i v * ρ j⁻¹)
    (he : ∀ v ∈ e.source, ρ (e v) = exp (i v))
    {ξ η : X} (hx : ξ ∈ e.source) (hy : η ∈ e.source)
    (hx' : i ξ ∈ Metric.eball 0 (expSeries F A).radius)
    (hy' : i η ∈ Metric.eball 0 (expSeries F A).radius) (j : H) :
    j⁻¹ * e ξ * j = e η ↔ j⁻¹ • ξ = η := by
  let E : A ≃ₐ[F] A := MulSemiringAction.toAlgEquiv F _ (ConjAct.toConjAct (ρ.toHomUnits j⁻¹))
  have hE (z : A) : E z = ρ j⁻¹ * z * ρ j := by
    change ρ j⁻¹ * z * ρ (j⁻¹)⁻¹ = _
    rw [inv_inv]
  have hm := map_exp_sub_one E (i ξ)
  rw [map_sub, map_one, sub_left_inj] at hm
  rw [← hr.eq_iff, map_mul, map_mul, he _ hx, he _ hy, ← hE, hm,
    ← hi.eq_iff, ha, inv_inv, ← hE]
  exact ⟨fun h => exponentialConjugacy (F := F) (A := A) ⟨E,_,hx',rfl⟩
    ⟨AlgEquiv.refl,_,hy',rfl⟩ h, fun h => congrArg exp h⟩

private theorem orbit_map {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [SigmaCompactSpace H] {X : Type x} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MulAction H X] [ContinuousSMul H X] (C : Subgroup H) (ξ : X)
    (hC : C = stabilizer H ξ) (hc : IsClosed (orbit H ξ)) :
    ∃ v : LeftQuotient C → X, (∀ j : H, v (Quotient.mk _ j) = j⁻¹ • ξ) ∧
      Topology.IsClosedEmbedding v := by
  subst C
  exact ⟨ActionOrbital.orbitFunction H ξ id, fun _ => rfl,
    Weighted.RationalLie.closedOrbitEmbedding H ξ hc⟩

private theorem orbit_integral {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H} {X : Type x} [TopologicalSpace X]
    [MulAction H X] {f : OpenPartialHomeomorph X H} (p : ChartOrbit ν f)
    {φ : SchwartzBruhat X} {b : SchwartzBruhat H} (hb : InChart f φ b) :
    HasCompactSupport (twistedOrbitFunction (MonoidHom.id H) p.m b) ∧
      orbitalIntegral p.m p.quotient b = p.eval φ := by
  have he : twistedOrbitFunction (MonoidHom.id H) p.m b = (φ : X → ℂ) ∘ p.orbit := by
    funext q
    induction q using Quotient.inductionOn with
    | h j =>
      rw [Function.comp_apply, p.orbit_mk, twistedOrbitFunction_mk]
      change b (j⁻¹ * p.m * j) = φ (j⁻¹ • p.ξ)
      by_cases hj : j⁻¹ • p.ξ ∈ f.source
      · rw [← p.equivariant j hj, hb.2.2 _ hj]
      have hz : b (j⁻¹ * p.m * j) = 0 := not_ne_iff.mp fun h => hj ((p.domain j).mpr (hb.2.1 h))
      exact hz.trans (not_ne_iff.mp (fun h => hj (hb.1 h))).symm
  rw [orbitalIntegral, twistedOrbitalIntegral, he]
  exact ⟨φ.hasCompactSupport.comp_isClosedEmbedding p.closed, rfl⟩

end FiberChart

open FiberChart

set_option maxHeartbeats 800000 in
theorem fiberChart : FiberChartStatement.{g,h,x,a,f} := by
  intro G _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _ μ _ _ _ ν _ _ θ ι V δ P u
    F _ _ _ _ A _ _ _ _ X _ _ _ _ _ _ i ρ e hθ hi hfix hd hf hu hr hii hic hi0 ha he hv hexp
  let W := i ⁻¹' Metric.eball 0 (expSeries F A).radius
  let f := e.restrOpen W (Metric.isOpen_eball.preimage hic)
  have h0 : (0 : X) ∈ W := by
    change i 0 ∈ Metric.eball 0 (expSeries F A).radius
    rw [hi0]
    exact Metric.mem_eball_self (exponentialPositiveRadius F A)
  have hsub : f.source ⊆ e.source := fun _ h => h.1
  have hV {ξ : X} (hx : ξ ∈ f.source) := hv (e.map_source (hsub hx))
  have hcmp {ξ η : X} (hx : ξ ∈ f.source) (hy : η ∈ f.source) (j : H) :
      j⁻¹ * e ξ * j = e η ↔ j⁻¹ • ξ = η :=
    compare (F := F) i ρ e hr hii ha hexp hx.1 hy.1 hx.2 hy.2 j
  have htest (φ : SchwartzBruhat X) (hs : Function.support φ ⊆ f.source) :
      InChart f φ (chartTransport e φ) := by
    obtain ⟨b,hb⟩ := GermDilation.transport e φ (hs.trans hsub)
    rw [chartTransport_eq hb]
    refine ⟨hs, ?_, fun v h => hb.2.2 v h.1⟩
    intro j hj
    have ht := hb.2.1 hj
    have h : e.symm j ∈ Function.support φ := by
      rw [Function.mem_support, ← hb.2.2 _ (e.map_target ht), e.right_inv ht]
      exact hj
    exact (e.right_inv ht) ▸ (show e (e.symm j) ∈ f.target from f.map_source (hs h))
  refine ⟨f, ⟨he,h0⟩, hsub, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro ξ hx η hy y
    rw [(fiberCentralizers ν θ ι V δ P hi hfix hd hf _ (hV hx)).1 _ (hV hy)]
    simp only [hcmp hx hy]
  · intro ξ hx hc m Z μZ q hnorm
    obtain ⟨a,heq,hpull⟩ := (fiberCentralizers ν θ ι V δ P hi hfix hd hf m (hV hx)).2
    have hz := hnorm.1
    obtain ⟨hri,_⟩ := hnorm.2
    obtain ⟨νC,qC,hpres,hC⟩ := hpull μZ
    have hstab : twistedCentralizer (MonoidHom.id H) m = stabilizer H ξ := by
      ext j
      change j⁻¹ * e ξ * j = e ξ ↔ j • ξ = ξ
      rw [hcmp hx hx, inv_smul_eq_iff, eq_comm]
    obtain ⟨v,hmk,hclosed⟩ := orbit_map _ ξ hstab hc
    have heqv (j : H) (hj : j⁻¹ • ξ ∈ f.source) : f (j⁻¹ • ξ) = j⁻¹ * m * j :=
      ((hcmp hx hj j).mpr rfl).symm
    have hdom (j : H) : j⁻¹ • ξ ∈ f.source ↔ j⁻¹ * m * j ∈ f.target := by
      constructor
      · intro hj
        rw [← heqv j hj]
        exact f.map_source hj
      · intro hj
        exact ((hcmp hx (f.map_target hj) j).mp (f.right_inv hj).symm).symm ▸ f.map_target hj
    let p : ChartOrbit ν f := ⟨m,ξ,νC,qC,hC,v,hmk,hclosed,hdom,heqv⟩
    refine ⟨p,rfl,rfl,⟨a,heq,hpres⟩,?_⟩
    intro φ hs
    obtain ⟨hcomp,hint⟩ := orbit_integral p (htest φ hs)
    have hdesc := (twistedOrbitalDescent μ ν θ ι V δ P u (chartTransport e φ) hθ hi.continuous hf).1
      m (hV hx) μZ p.central q p.quotient a hnorm p.normalized heq hpres hcomp
    rw [tensorLift, hdesc, hu, one_mul]
    exact congrArg ((δ : ℂ)⁻¹ * ·) hint
  · intro y q hy φ hs
    apply integral_eq_zero_of_ae
    filter_upwards with z
    induction z using Quotient.inductionOn with
    | h x =>
      rw [twistedOrbitFunction_mk]
      by_contra hn
      obtain ⟨g, _, j, hj, _, hg⟩ := (hf u (chartTransport e φ)).1 _ hn
      have ht := (htest φ hs).2.1 hj
      apply hy _ (f.map_target ht)
      change IsTwistedConjugate ⊤ θ.toMonoidHom (ι (f (f.symm j))) y
      rw [f.right_inv ht]
      refine ⟨(x * g)⁻¹, Subgroup.mem_top _, ?_⟩
      change g * ι j * (θ g)⁻¹ = x⁻¹ * y * θ x at hg
      change ((x * g)⁻¹)⁻¹ * ι j * θ ((x * g)⁻¹) = y
      rw [inv_inv, map_inv, map_mul, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (ι j),
        ← mul_assoc g, ← mul_assoc g, hg]
      group

end Langlands.Endoscopy.Generic
