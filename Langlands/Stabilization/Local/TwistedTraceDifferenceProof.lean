import Langlands.Stabilization.Local.TwistedTraceDifference
import Langlands.Stabilization.Local.TwistedRegularTransferProof
import Langlands.Stabilization.Local.TwistedConditionalProof
import Langlands.Stabilization.Local.Schwartz.CuspidalVanishingProof
import Langlands.Stabilization.Local.Schwartz.FourierSeriesProof
import Langlands.Stabilization.Local.Schwartz.RationalityProof

/-! # Recovering the identity of continuations from the two series -/

noncomputable section
open Classical MeasureTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open HarmonicAnalysis Spectral Chamber Schwartz GMFamily EndoscopicSpectrum
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v w
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Φ : Finset E} {a : Submodule ℝ E} {Λ : AddSubgroup a}
  {σ : Measure (RealTorus Λ)} [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
  {ω : parabolics Φ a → a → ℝ}

private theorem compare_continuations (full : FullLattice Λ) {Z Y p : Torus Λ → ℂ}
    (hz : Vanishes σ ω Z) (hy : Vanishes σ ω Y) (hp : p ∈ regular Λ)
    (he : ∀ t, p (contour 0 t) = Z (contour 0 t) - Y (contour 0 t)) :
    LinkPair.TraceDifference σ ω p := by
  refine ⟨Z, Y, ?_⟩
  have rat (B : Torus Λ → ℂ) (h : Vanishes σ ω B) :
      IsCorootRational (fun r : Φ => restrictedRoot a r) B := by
    obtain ⟨L, hl, hc, _⟩ := h
    exact ⟨L, hl, hc⟩
  obtain ⟨L, hl, g, hg, hc⟩ := isCorootRational_sub (rat Z hz) (rat Y hy)
  let H := (g - p * denominator L) * denominator L
  have hD := Schwartz.denominator_mem_regular L
  have hH : H ∈ regular Λ :=
    (regular Λ).mul_mem ((regular Λ).sub_mem hg ((regular Λ).mul_mem hp hD)) hD
  have zero (t : RealTorus Λ) : H (contour 0 t) = 0 := by
    simp only [H, Pi.mul_apply, Pi.sub_apply]
    by_cases h : denominator L (contour 0 t) = 0
    · exact mul_eq_zero_of_right _ h
    rw [he, ← hc _ h, Pi.sub_apply, sub_self, zero_mul]
  have coeff (x : Λ) : shifted σ 0 H x = 0 := by
    simp [shifted, zero]
  refine ⟨L, hz, hy, hl, ?_⟩
  intro z h
  have h0 := (regularChamber full σ H hH).2.2.1 z
  simp only [coeff, zero_mul, finsum_zero] at h0
  have hz' := (mul_eq_zero.mp h0).resolve_right h
  have e : g z = p z * denominator L z := sub_eq_zero.mp hz'
  exact mul_right_cancel₀ h (e.symm.trans (hc z h).symm)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
  {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
  {G : N → SourceSpace F} {U : ∀ g, SourceLevi (G g) M}
  {D : PointFamily.{v} U} {S : CompactSystem (fun g => (G g).tests)}
  {H : PointLaws D S} {P : PointMeasures D} {O : OrdinaryMaps H}
  {A : StableCoordinates M}

namespace MeasuredPair
variable (R : MeasuredPair.{v,w} C A P O)

private theorem off_capture {f : X.tests.Q} {s : Finset (HeightImage M.α)}
    (hs : R.Captures f s) {x : HeightImage M.α} (hx : x ∉ s) :
    (sourceChart M).component x (R.difference f) = 0 := by
  let q := (sourceChart M).component x (R.difference f)
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective (sourceChart M).compact.kernel q
  change q = 0
  rw [← hu, Submodule.Quotient.mk_eq_zero, Tests.kernel, Submodule.mem_iInf]
  intro i
  have h : (sourceChart M).compact.eval i q = 0 := by
    unfold q
    rw [OrbitalChart.eval_component]
    by_cases e : (sourceChart M).ht i = x
    · exact mul_eq_zero_of_right _ (hs i (e.symm ▸ hx))
    simp [HeightChart.point, e]
  rw [← hu] at h
  exact LinearMap.mem_ker.mpr h

private theorem compare_traces (full : FullLattice Λ) (e : HeightImage M.α ≃+ Λ)
    (χ : Dist M.tests) (f : X.tests.Q) (s : Finset (HeightImage M.α))
    (hs : R.Captures f s) (ho : VanishingTrace (M := M) e σ ω χ (R.theta f))
    (he : VanishingTrace (M := M) e σ ω χ (R.thetaE f)) :
    LinkPair.TraceDifference σ ω (R.polynomial e χ f s) := by
  obtain ⟨ro, Z, hz, zo⟩ := ho
  obtain ⟨re, Y, hy, ye⟩ := he
  apply compare_continuations full hz hy
  · unfold polynomial
    exact (Spectral.regular Λ).sum_mem fun x _ =>
      (Spectral.regular Λ).smul_mem (monomial_mem_regular _) _
  intro u
  have eo := congrFun zo u
  have ee := congrFun ye u
  change R.polynomial e χ f s (contour 0 u) =
    imaginaryRestriction Z u - imaginaryRestriction Y u
  rw [← eo, ← ee, series, series,
    ← (((fourierSeries Λ full σ).1 _ ro).1 u).tsum_sub (((fourierSeries Λ full σ).1 _ re).1 u)]
  have diff : R.difference f = R.theta f - R.thetaE f := R.bottom.symm.map_sub _ _
  rw [tsum_eq_sum (s := s.image e) ?_, Finset.sum_image e.injective.injOn]
  · simp only [polynomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomial_contour,
      LinearMap.zero_apply, Complex.ofReal_zero, Complex.exp_zero, one_mul, e.symm_apply_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [diff, map_sub]
    erw [map_sub χ, mul_comm, mul_sub]
  · intro y hy'
    have hn : e.symm y ∉ s := fun h => hy' (Finset.mem_image.mpr ⟨_, h, e.apply_symm_apply y⟩)
    rw [← mul_sub]
    erw [← map_sub χ, ← map_sub, ← diff, R.off_capture hs hn, map_zero, mul_zero]

end MeasuredPair

theorem twistedTraceDifference : TwistedTraceDifferenceStatement.{v,w} := by
  intro tr ch F _ _ _ _ _ X M t L C N _ _ _ _ G U D S H P O A R E _ _ _ Φ a Λ neg full
    e σ _ _ ω part J Rep B χ ho he sep
  have hd := fun ρ f s hs => R.compare_traces full e (χ ρ) f s hs (ho ρ f) (he ρ f)
  refine ⟨hd, fun h => ?_⟩
  have ht := ((twistedConditional R h).2 neg full e σ ω part B χ hd sep).1
  obtain ⟨K, hk, lifts, eq⟩ := twistedRegularTransfer tr ch R
  refine ⟨ht, K, hk, fun d hreg => ⟨?_, (eq ht).mp h d hreg⟩⟩
  obtain ⟨W, hw, hW, b, hb, hs⟩ := (lifts d hreg).1
  have inside : W ⊆ R.locus := by
    intro y hy
    obtain ⟨p, rfl⟩ := hW hy
    exact R.regular p
  exact ⟨b, fun i => ⟨W, hw, inside, hs i⟩, hb⟩

end Langlands.Stabilization.Local.Twisted
