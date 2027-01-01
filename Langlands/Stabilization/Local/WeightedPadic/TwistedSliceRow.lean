import Langlands.Stabilization.Local.WeightedPadic.TwistedOrbitalDensity
import Langlands.Stabilization.Local.WeightedPadic.TwistedRegularConullProof
import Langlands.Endoscopy.Weighted.TwistedSpanningProof
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower

/-! # Covariant distributions on regular twisted classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Topology MulAction
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open HarmonicAnalysis.Distribution
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open private Twisted.smooth_source from Langlands.Stabilization.Local.TwistedDimensionProof
open private orbital_support orbital_pull from Langlands.Stabilization.Local.WeightedPadic.TwistedOrbitalDensity
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] Endoscopy.TwistedSpace.quotientMeasurableSpace
attribute [local instance] Endoscopy.TwistedSpace.quotientBorelSpace

namespace SliceTopology
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (M : SourceSpace F)

theorem locally_constant : IsLocallyConstant M.D.ω := by
  let _ : NonarchimedeanGroup (rationalPoints M.G) := Plancherel.rationalPoints_nonarchimedeanGroup M.G
  exact Twisted.smooth_source M

variable [CharZero F]

theorem dense_regular : Dense {x | Nonempty (RegularModel M.α x)} :=
  Measure.dense_of_ae (TraceCriterion.regularConull M)

/-- A nonzero covariant distribution supported on one regular class is a
multiple of the given neutral orbital integral, including its discriminant. -/
theorem regular_row (hu : AdmissibleCharacter M) (p : Regular M.α)
    (T : Distribution (rationalPoints M.G))
    (hs : T ∈ supportedOn (range fun g => (rationalTwist M.α).conj g p.val))
    (hc : ∀ g, pushforward (BaseChange.twistedConjugationHomeomorph (rationalPoints.map M.α.hom) g)
      T = (M.D.ω g : ℂ) • T) : ∃ c : ℂ, T = c • M.D.normalized M.d p := by
  let _ : NonarchimedeanGroup (rationalPoints M.G) := Plancherel.rationalPoints_nonarchimedeanGroup M.G
  let B := rationalTwist M.α
  let act : MulAction (rationalPoints M.G) (rationalPoints M.G) :=
    { smul := fun g x => B.conj g⁻¹ x
      one_smul := fun x => by
        change B.conj (1 : rationalPoints M.G)⁻¹ x = x
        rw [inv_one]
        exact (B.centralizer x).one_mem
      mul_smul := fun g h x => by
        change B.conj (g * h)⁻¹ x = B.conj g⁻¹ (B.conj h⁻¹ x)
        rw [mul_inv_rev, B.conj_mul] }
  let _ : SMul (rationalPoints M.G) (rationalPoints M.G) := act.toSMul
  let hcAct : ContinuousSMul (rationalPoints M.G) (rationalPoints M.G) := by
    constructor
    have ht : Continuous (rationalPoints.mapEquiv M.α) :=
      Langlands.AlgebraicGeometry.PointTopology.continuous_rationalPointMap F M.α.hom.hom.hom
    change Continuous fun z : rationalPoints M.G × rationalPoints M.G =>
      (z.1⁻¹)⁻¹ * z.2 * rationalPoints.mapEquiv M.α z.1⁻¹
    exact (continuous_fst.inv.inv.mul continuous_snd).mul (ht.comp continuous_fst.inv)
  let O := orbit (rationalPoints M.G) p.val
  have he : O = range (fun g => B.conj g p.val) := by
    ext y
    exact ⟨by rintro ⟨g,rfl⟩; exact ⟨g⁻¹,rfl⟩,
      by rintro ⟨g,rfl⟩; exact ⟨g⁻¹, by change B.conj (g⁻¹)⁻¹ p.val = _; rw [inv_inv]⟩⟩
  have ho : IsClosed O := by
    have e : O = range (cosetOrbit B p.val (M.D.le p)) := by
      rw [he]
      ext y
      constructor
      · rintro ⟨g,rfl⟩
        exact ⟨Quotient.mk _ g,rfl⟩
      · rintro ⟨q,rfl⟩
        obtain ⟨g,rfl⟩ := Quotient.exists_rep q
        exact ⟨g,rfl⟩
    rw [e]
    exact (semisimpleOrbitProper M.G M.D.reductive M.α M.D.finiteOrder p.val
      (M.D.model p).toSemisimpleModel (M.D.le p)).isClosedMap.isClosed_range
  have inv (g x : rationalPoints M.G) (hx : x ∈ O) : g • x ∈ O := by
    obtain ⟨k,rfl⟩ := hx
    exact ⟨g*k,mul_smul g k _⟩
  have ht (g : rationalPoints M.G) : pushforward (Homeomorph.smul g) T = (M.D.ω g : ℂ) • T := by
    have heq : Homeomorph.smul (α := rationalPoints M.G) g =
        BaseChange.twistedConjugationHomeomorph (rationalPoints.map M.α.hom) g := by
      apply Homeomorph.ext
      intro x
      change (g⁻¹)⁻¹ * x * rationalPoints.mapEquiv M.α g⁻¹ = _
      rw [inv_inv, map_inv]
      rfl
    rw [heq]
    exact hc g
  have hT : T ∈ supportedOn O := by rw [he]; exact hs
  have h0 (S : Distribution (rationalPoints M.G)) (hz : S ∈ supportedOn (O \ O)) : S = 0 := by
    ext f
    exact hz f (by simp)
  obtain ⟨hneg,hpos⟩ := TwistedSpanningProof.open_orbit_step M.D.ω (locally_constant M) ho inv
    (mem_orbit_self p.val) isOpen_univ (univ_inter O) T hT ht
  by_cases h : PositiveStabilizer M.D.ω p.val
  · have hk : B.centralizer p.val ≤ M.D.ω.ker := by
      intro g hg
      obtain ⟨q,hq,hgq⟩ := h g (show B.conj g⁻¹ p.val = p.val from (B.centralizer p.val).inv_mem hg)
      have hn := hu.1 g
      rw [hgq, Complex.norm_ratCast, abs_of_pos (by exact_mod_cast hq)] at hn
      have hq1 : q = 1 := by exact_mod_cast hn
      change M.D.ω g = 1
      apply Units.ext
      simp [hgq, hq1]
    let L : Distribution (rationalPoints M.G) := integrateForms (M.D.neutral p).ν
      (weightedRestriction B p.val (M.D.le p) M.D.ω) (M.d p)
    have hl := orbital_support B (fun _ _ => rfl) (locally_constant M) p.val ho.isLocallyClosed hk
      (M.D.le p) (M.D.neutral p) (M.d p) L (fun _ => rfl)
    have hlc (g : rationalPoints M.G) : pushforward (Homeomorph.smul g) L = (M.D.ω g : ℂ) • L := by
      ext k
      exact orbital_pull (M := M) p.val (M.D.le p) (M.D.neutral p) g k
        (Hecke.TestFunction.pullback (Homeomorph.smul g) k) (fun _ => rfl)
    obtain ⟨c,hc'⟩ := hpos L hl.1 hlc hl.2
    refine ⟨c / sqrtDiscriminant M.α p.val, ?_⟩
    change T = _ • (sqrtDiscriminant M.α p.val • L)
    rw [smul_smul, div_mul_cancel₀ _ (M.D.discriminant_ne_zero p)]
    exact sub_eq_zero.mp (h0 _ hc')
  · exact ⟨0, by rw [zero_smul]; exact h0 _ (hneg h)⟩

end SliceTopology
end Langlands.Stabilization.Local.WeightedPadic
