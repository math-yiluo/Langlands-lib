import Langlands.Endoscopy.EllipticSL2.RealStability
import Langlands.Endoscopy.EllipticSL2.RealTateIntegral

/-! # Individual rational orbital integrals for real elliptic transfer -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2

open RealSheets _root_.Langlands.Endoscopy.EllipticSL2.Geometric

attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact sl2_locallyCompact

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

private theorem lambda_ne_zero (a : ℝˣ) : realLambda a ≠ 0 := by
  intro h
  simpa [h] using realLambda_sq a

variable {d : ℝ} [Fact (¬ IsSquare d)] [MeasurableSpace (SL(2, ℝ))]
  [BorelSpace (SL(2, ℝ))] [MeasurableSpace (Torus d)]
  (a : ℝˣ) (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure] (dt : Measure (Torus d)) (t : ℝˣ)
  (f f₀ : groupTests) (g : torusTests d)

local notation "hl" => And.left ((And.left (And.right localStatement)) d)
local notation "Λ" => realLambda a
local notation "vR" => AbsoluteValue.abs

/-- Ordinary and genuine transfer with all compatible quotient measures and
all auxiliary characters satisfying the parameter comparison. -/
def AllRealTransfers : Prop :=
  ∀ (u : ℝˣ), u ∉ normSubgroup d → ∀ (m : RegularMeasures d u),
    (∀ z hz, CompatibleOrbits μ dt (m z hz)) →
    Transfers f.val vR Λ t m g.val ∧ TransfersRoot f.val vR Λ t m (genuineEquiv hl g.val) ∧
      ∀ (ρ χ : (Extension d)ˣ →* ℂˣ) (θ : Torus d →* ℂˣ) (s : ℝˣ),
        IsChi d χ → (∀ x, rootParameter χ x * θ (hilbertMap d x) = 1) →
        TransfersAuxiliary f.val vR Λ t ρ χ θ s m
          (auxiliaryComparison ρ hl (genuineEquiv hl g.val))

/-- Invert the stable sum of the reference test and the prescribed real transfer to
obtain the two rational orbital integrals at every regular point. -/
def PrescribesRealOrbits : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℝ K] [IsGalois ℝ K] [IsAlgClosed K]
    (z : Torus d) (hz : z.val.val.im ≠ 0) (u : ℝˣ) (hu : u ∉ normSubgroup d)
    (ν : OrbitMeasures z u), CompatibleOrbits μ dt ν → ∀ i : Bool,
      orbitValue ν f.val i = orbitFromTransfer vR Λ t z
        (stableIntegral K ν f₀.val hl hz hu) (g.val z) (orbitRep z u i)

variable [BorelSpace (Torus d)] [dt.IsHaarMeasure]

theorem allRealTransfers_iff :
    AllRealTransfers a μ dt t f g ↔ g = realTransfer a μ dt t f := by
  constructor
  · intro h
    obtain ⟨m, hm, he⟩ := exists_realTransfer a μ dt t
    exact (he f g).mp (h _ (neg_one_not_norm d) m hm).1
  · intro h u hu m hm
    exact ⟨(transfers_iff_eq_realTransfer a μ dt t hu hm f g).mpr h,
      (transfersRoot_iff_eq_realTransfer a μ dt t hu hm f g).mpr h, fun ρ χ θ s hχ hθ =>
      (transfersAuxiliary_iff_eq_realTransfer a μ dt t hu hm f g ρ χ θ s hχ hθ).mpr h⟩

section Regular

variable {z : Torus d} (hz : z.val.val.im ≠ 0) {u : ℝˣ} (hu : u ∉ normSubgroup d)
  (ν : OrbitMeasures z u) (hν : CompatibleOrbits μ dt ν)

include hz hu hν in
theorem realTransfer_eq_difference :
    (realTransfer a μ dt t f).val z = normWeight d (t : ℝ) *
      (baseFactor vR Λ z * orbitalDifference ν f.val) := by
  obtain ⟨m, hm⟩ := exists_regularMeasures u μ dt
  have h := (transfers_iff_eq_realTransfer a μ dt t hu hm f _).mpr rfl
  have e := (transfers_iff_difference _ _ _ _ hl m hu _).mp h z hz
  have hf := test_continuous matrixCoords_proper.continuous f
  have he (i : Bool) : orbitValue (m z hz) f.val i = orbitValue ν f.val i := by
    rw [(hm z hz).orbitValue_eq hz hf f.property.1, hν.orbitValue_eq hz hf f.property.1]
  rw [e, orbitalDifference, orbitalDifference, he, he]

include hν in
/-- A single compatible pair of quotients suffices to compute the transfer by the
real Tate pairing. -/
theorem realTransfer_eq_pairing (τ : Extension d →ₐ[ℝ] ℂ) :
    (realTransfer a μ dt t f).val z = normWeight d (t : ℝ) * normWeight d (a : ℝ) *
      Complex.I * 2 * (Real.sqrt (-d) : ℂ) * (z.val.val.im : ℂ) *
      realTateIntegral τ ν f.val hz hu := by
  rw [realTateIntegral_eq, realTransfer_eq_difference a μ dt t f hz hu ν hν, real_baseFactor a hz]
  ring

end Regular

theorem PrescribesRealOrbits.transfers (hp : PrescribesRealOrbits a μ dt t f f₀ g) :
    AllRealTransfers a μ dt t f g := by
  rw [allRealTransfers_iff]
  obtain ⟨m, hm, he⟩ := exists_realTransfer a μ dt t
  apply (he f g).mp
  rw [transfers_iff_difference _ _ _ _ hl m (neg_one_not_norm d) _]
  intro z hz
  let K := AlgebraicClosure ℝ
  exact ((orbitFromTransfer_iff K hl hz (neg_one_not_norm d) (m z hz) f.val vR Λ t
    (lambda_ne_zero a) _ (g.val z)).mp (hp K z hz _ (neg_one_not_norm d) _ (hm z hz))).2

theorem prescribesRealOrbits_iff (hf : SameRealRegularIntegrals μ f f₀) :
    PrescribesRealOrbits a μ dt t f f₀ g ↔ AllRealTransfers a μ dt t f g := by
  refine ⟨PrescribesRealOrbits.transfers a μ dt t f f₀ g, ?_⟩
  intro hg K _ _ _ _ z hz u hu ν hν
  apply (orbitFromTransfer_iff K hl hz hu ν f.val vR Λ t (lambda_ne_zero a) _ _).mpr
  refine ⟨hf.1 K d z hz u hu dt ν hν, ?_⟩
  rw [(allRealTransfers_iff a μ dt t f g).mp hg, realTransfer_eq_difference a μ dt t f hz hu ν hν]

/-- Prescribe both real orbital integrals at every regular point while keeping all
regular stable integrals unchanged. -/
theorem exists_prescribesRealOrbits_iff :
    (∃ f, SameRealRegularIntegrals μ f f₀ ∧ PrescribesRealOrbits a μ dt t f f₀ g) ↔
      ∀ z, g.val z⁻¹ = g.val z := by
  rw [← exists_realTransfer_fixed_regular_iff μ a dt t f₀ g]
  refine exists_congr fun f => and_congr_right fun hf => ?_
  rw [prescribesRealOrbits_iff a μ dt t f f₀ g hf, allRealTransfers_iff, eq_comm]

end Langlands.Endoscopy.EllipticSL2
