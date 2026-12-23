import Langlands.Endoscopy.EllipticSL2.TateIntegral
import Langlands.Endoscopy.EllipticSL2.RealNormalizedTransfer
import Langlands.Endoscopy.LocalDuality.RealBoundary

/-! # Real elliptic transfer as a Tate-weighted orbital integral -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

namespace Langlands.Endoscopy.EllipticSL2

open _root_.AlgebraicGeometry GroupScheme LocalDuality TransferFactor StableOrbit
open scoped MatrixGroups

local instance : IsAlgClosure ℝ ℂ := ⟨inferInstance, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩

variable {d : ℝ} [Fact (¬ IsSquare d)] (τ : Extension d →ₐ[ℝ] ℂ)

local notation "deg" => Algebra.IsQuadraticExtension.finrank_eq_two ℝ (Extension d)
local notation "κ" => quadraticKappa ℝ (Extension d) ℂ (deg) τ
local notation "hl" => And.left ((And.left (And.right localStatement)) d)

/-- The real cocharacter pairing reads the relative sign of the upper-right entry. -/
theorem orbitalClass_real_pairing (z : Torus d) (δ : SL(2, ℝ)) (h : Matches z δ) (v : ℂˣ) :
    HasRealNormValue (Extension d) κ (orbitalClass τ hl z δ h) v ↔
      (v : ℂ) = classSign z δ := by
  let t := orbitalUnit hl z δ h
  have he : classSign z δ = if 0 < (t : ℝ) then 1 else -1 :=
    (normWeight_unit (d := d) t).trans ((localStatement.2.1 d).2 t)
  rw [hasRealNormValue_iff_sign _ (deg) τ (orbitalClass_spec τ hl z δ h), he, Units.ext_iff]
  change (v : ℂ) = ((if 0 < (t : ℝ) then 1 else -1 : ℂˣ) : ℂ) ↔ _
  split <;> simp

theorem readsClassSign_realTate :
    ReadsClassSign ℝ ℂ d (HasRealNormValue (Extension d) κ) := by
  rw [readsClassSign_iff_orbitalClass τ hl]
  intro z δ h
  refine ⟨?_, orbitalClass_real_pairing τ z δ h⟩
  exact ⟨_, (hasRealNormValue_iff_sign _ (deg) τ (orbitalClass_spec τ hl z δ h) _).mpr rfl⟩

namespace Geometric

variable {z : Torus d} (hz : z.val.val.im ≠ 0) {u : ℝˣ} (hu : u ∉ normSubgroup d)
  (ν : OrbitMeasures z u) (f : SL(2, ℝ) → ℂ)

/-- The geometric orbital sum weighted by evaluation of the real cocharacter pairing
at the nontrivial dual fixed point. -/
def realTateIntegral (hz : z.val.val.im ≠ 0) (hu : u ∉ normSubgroup d) : ℂ :=
  letI := Finite.of_equiv Bool (twoClasses ℂ hl hz hu)
  kappaOrbitalIntegral _ _ (action_lc ℝ ℂ) (family ℂ hl hz hu ν)
    (pairedWeight ℂ transporter hz (HasRealNormValue (Extension d) κ)) (test ℂ f)

theorem realTateIntegral_eq : realTateIntegral τ ν f hz hu = orbitalDifference ν f :=
  kappa_sum ℂ transporter hz _ hl hu ν f (readsClassSign_realTate τ)

theorem realTateIntegral_change (τ' : Extension d →ₐ[ℝ] ℂ) :
    realTateIntegral τ ν f hz hu = realTateIntegral τ' ν f hz hu := by
  rw [realTateIntegral_eq, realTateIntegral_eq]

section Regular

variable (L : ℂ) (t : ℝˣ) (m : RegularMeasures d u)

theorem transfers_iff_realTateIntegral (g : Torus d → ℂ) :
    Transfers f AbsoluteValue.abs L t m g ↔ ∀ (w : Torus d) (hw : w.val.val.im ≠ 0),
      g w = normWeight d (t : ℝ) *
        (baseFactor AbsoluteValue.abs L w * realTateIntegral τ (m w hw) f hw hu) := by
  simp only [realTateIntegral_eq, transfers_iff_difference f AbsoluteValue.abs L t hl m hu g]

theorem transfersRoot_iff_realTateIntegral (hL : L ^ 2 = normWeight d (-1)) (g : Torus d → ℂ) :
    TransfersRoot f AbsoluteValue.abs L t m (genuineEquiv hl g) ↔
      ∀ (w : Torus d) (hw : w.val.val.im ≠ 0),
        g w = normWeight d (t : ℝ) *
          (baseFactor AbsoluteValue.abs L w * realTateIntegral τ (m w hw) f hw hu) :=
  (transfersRoot_iff f AbsoluteValue.abs L t hl m hL g).trans
    (transfers_iff_realTateIntegral τ hu f L t m g)

theorem transfersAuxiliary_iff_realTateIntegral (hL : L ^ 2 = normWeight d (-1))
    (ρ χ : (Extension d)ˣ →* ℂˣ) (θ : Torus d →* ℂˣ) (s : ℝˣ) (hχ : IsChi d χ)
    (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1) (g : Torus d → ℂ) :
    TransfersAuxiliary f AbsoluteValue.abs L t ρ χ θ s m
      (auxiliaryComparison ρ hl (genuineEquiv hl g)) ↔
      ∀ (w : Torus d) (hw : w.val.val.im ≠ 0),
        g w = normWeight d (t : ℝ) *
          (baseFactor AbsoluteValue.abs L w * realTateIntegral τ (m w hw) f hw hu) :=
  (transfersAuxiliary_iff f AbsoluteValue.abs L t ρ χ θ s hl m hχ hθ _).trans
    (transfersRoot_iff_realTateIntegral τ hu f L t m hL g)

end Regular

open MeasureTheory RealSheets

attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact sl2_locallyCompact

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))] [MeasurableSpace (Torus d)]
  (a : ℝˣ) (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure] (dt : Measure (Torus d)) (t : ℝˣ)
  {m : RegularMeasures d u} (h : ∀ w hw, CompatibleOrbits μ dt (m w hw)) (φ : groupTests)

include h in
/-- The Whittaker-normalized transfer at the additive parameter `a` and pinning scale `t`. -/
theorem realTransfer_eq_realTateIntegral :
    (realTransfer a μ dt t φ).val z = normWeight d (t : ℝ) * normWeight d (a : ℝ) *
      Complex.I * 2 * (Real.sqrt (-d) : ℂ) * (z.val.val.im : ℂ) *
      realTateIntegral τ (m z hz) φ.val hz hu := by
  rw [realTateIntegral_eq, realTransfer_explicit a μ dt t hu h φ hz]

include h in
theorem realTransfer_lecture_realTateIntegral :
    (realTransfer a μ dt 1 φ).val z = lectureFactor AbsoluteValue.abs (realLambda a) z *
      realTateIntegral τ (m z hz) φ.val hz hu := by
  rw [realTateIntegral_eq, realTransfer_lecture a μ dt hu h φ hz]

end Geometric
end Langlands.Endoscopy.EllipticSL2
