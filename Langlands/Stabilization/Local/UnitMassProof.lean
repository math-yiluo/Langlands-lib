import Langlands.Stabilization.Local.UnitMass
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.Analysis.Local.QuotientMass

/-! # The volume formula and strict positivity for stable unit integrals -/

noncomputable section
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.UnitMass

open GroupScheme HarmonicAnalysis Endoscopy Endoscopy.SimultaneousTransfer Weighted
open Langlands.AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v

private theorem continuousOrbit {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {X : Type v} [TopologicalSpace X]
    (B : Langlands.Endoscopy.TwistedSpace G X) (hB : B.IsTopological)
    (x : X) {H : Subgroup G} (hx : H ≤ B.centralizer x) :
    Continuous (cosetOrbit B x hx) := by
  have h : Continuous fun g : G => B.conj g x :=
    (Endoscopy.SimultaneousTransfer.TwistedSpace.continuous_conj B hB).comp
      (continuous_id.prodMk continuous_const)
  unfold cosetOrbit QuotientIntegration.descend
  exact h.quotient_lift _

private theorem rational {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (A : SourceSpace F) (R : StableSource A)
    (K : Set (rationalPoints A.G)) (ho : IsClopen K) (hc : IsCompact K) (p : Regular A.α) :
    A.D.normalized A.d p (test A K ho hc) = (mass A K p : ℂ) ∧
    0 ≤ mass A K p ∧
    (0 < mass A K p ↔ ∃ g, (rationalTwist A.α).conj g p.val ∈ K) := by
  let π := cosetOrbit (rationalTwist A.α) p.val (A.D.le p)
  let W := weightedOrbit (rationalTwist A.α) p.val (A.D.le p) A.D.ω (test A K ho hc)
  have hπ : Continuous π := continuousOrbit (rationalTwist A.α)
    (rationalTwist_isTopological A.α) p.val (A.D.le p)
  have heq : W = (π ⁻¹' K).indicator (fun _ => (1 : ℂ)) := by
    funext q
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    unfold W weightedOrbit
    rw [R.trivial, dite_eq_left (by simp)]
    change (1 : ℂ) * K.indicator 1 (π (Quotient.mk _ g)) = _
    rw [one_mul]
    by_cases hg : π (Quotient.mk _ g) ∈ K
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (Set.mem_preimage.mpr hg)]
      rfl
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (mt Set.mem_preimage.mp hg)]
  have hop := ho.isOpen.preimage hπ
  have hi : Integrable W (A.D.neutral p).ν := A.d p (test A K ho hc)
  rw [heq, integrable_indicator_iff hop.measurableSet, integrableOn_const_iff] at hi
  have hfin : (A.D.neutral p).ν (π ⁻¹' K) < ⊤ := hi.resolve_left (by simp)
  let : (A.D.neutral p).ν.IsOpenPosMeasure := (A.D.neutral p).compat.isOpenPosMeasure
  have hd : ((sqrtDiscriminant A.α p.val).re : ℂ) = sqrtDiscriminant A.α p.val := rfl
  have hpos : 0 < (sqrtDiscriminant A.α p.val).re := by
    refine lt_of_le_of_ne (Real.sqrt_nonneg _) ?_
    intro h
    apply A.D.discriminant_ne_zero p
    rw [← hd, ← h, Complex.ofReal_zero]
  refine ⟨?_, mul_nonneg hpos.le measureReal_nonneg, ?_⟩
  · change sqrtDiscriminant A.α p.val * (∫ q, W q ∂(A.D.neutral p).ν) = _
    rw [heq, integral_indicator_const (1 : ℂ) hop.measurableSet, Complex.real_smul, mul_one,
      mass, Complex.ofReal_mul, hd]
  · constructor
    · intro hp
      have hn : (π ⁻¹' K).Nonempty := by
        by_contra h
        change 0 < _ * (A.D.neutral p).ν.real (π ⁻¹' K) at hp
        simp [Set.not_nonempty_iff_eq_empty.mp h] at hp
      obtain ⟨q, hq⟩ := hn
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      exact ⟨g, hq⟩
    · rintro ⟨g, hg⟩
      have hn : (π ⁻¹' K).Nonempty := ⟨Quotient.mk _ g, hg⟩
      exact mul_pos hpos (ENNReal.toReal_pos (hop.measure_pos _ hn).ne' hfin.ne)

theorem unitMass : Statement.{u} := by
  intro laws F _ _ _ _ _ A R K ho hc p
  have h := rational A R K ho hc
  have hsum : 0 ≤ stableMass A R K p :=
    Finset.sum_nonneg fun r _ => (h r).2.1
  have hiff : 0 < stableMass A R K p ↔ ∃ y ∈ K, geometricConjugate A.α p.val y := by
    constructor
    · intro hp
      have hex : ∃ r ∈ (R.classes p).reps, 0 < mass A K r := by
        by_contra! hn
        exact hp.not_ge (Finset.sum_nonpos hn)
      obtain ⟨r, hr, hrpos⟩ := hex
      obtain ⟨g, hg⟩ := (h r).2.2.mp hrpos
      refine ⟨_, hg, ((R.classes p).stable r hr).trans ?_⟩
      exact (StableRepresentatives.geometricConjugate_iff A.α r.val _).mpr
        ⟨_, (StableRepresentatives.conj_ext A.α g r.val).symm⟩
    · rintro ⟨y, hy, hgeo⟩
      obtain ⟨r, hr, g, hg⟩ := (R.classes p).covers y hgeo
      exact Finset.sum_pos' (fun s _ => (h s).2.1)
        ⟨r, hr, (h r).2.2.mpr ⟨g, hg.symm ▸ hy⟩⟩
  refine ⟨(h p).1, (h p).2.1, (h p).2.2, ?_, hsum, hiff, ?_⟩
  · refine (((laws A A).2.1 R p).2 (test A K ho hc)).trans ?_
    rw [stableMass, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun r _ => (h r).1
  · intro hp
    exact hiff.mpr ⟨p.val, hp, 1, TwistedSpace.conj_one _ _⟩

end Langlands.Stabilization.Local.UnitMass
