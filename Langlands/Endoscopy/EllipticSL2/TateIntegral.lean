import Langlands.Endoscopy.EllipticSL2.GeometricKappa
import Langlands.Endoscopy.EllipticSL2.OrbitalInvariant
import Langlands.Endoscopy.EllipticSL2.Transfer

/-! # The nonarchimedean elliptic transfer equation as a Tate-weighted orbital integral -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

namespace Langlands.Endoscopy.EllipticSL2

open _root_.AlgebraicGeometry GroupScheme LocalDuality TransferFactor StableOrbit
open scoped MatrixGroups

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
  {d : F} [Fact (¬ IsSquare d)] (τ : Extension d →ₐ[F] K)

/-- It suffices to evaluate the pairing on the explicit relative-entry classes. -/
theorem readsClassSign_iff_orbitalClass (hl : LocalClasses d)
    (P : NormOneH1 F (Extension d) K → ℂˣ → Prop) :
    ReadsClassSign F K d P ↔ ∀ (z : Torus d) (δ : SL(2, F)) (h : Matches z δ),
      let c := orbitalClass τ hl z δ h
      (∃ v, P c v) ∧ ∀ v, P c v ↔ (v : ℂ) = classSign z δ := by
  constructor
  · intro hp z δ h
    obtain ⟨⟨g,hg⟩,hv⟩ := hp z h.1 δ h.2
    obtain ⟨c,⟨hc,he⟩,_⟩ := hv g hg
    have eq := (isTorusTransporterClass_iff_orbitalClass τ hl z δ h c).mp
      ((isTorusTransporterClass_iff z δ c).mpr ⟨g,hg,hc⟩)
    exact eq ▸ he
  · intro hp z hz δ hδ
    let h : Matches z δ := ⟨hz,hδ⟩
    have hclass := isTorusTransporterClass_iff_orbitalClass τ hl z δ h
    obtain ⟨g,hg,_⟩ := (isTorusTransporterClass_iff z δ _).mp ((hclass _).mpr rfl)
    refine ⟨⟨g,hg⟩, ?_⟩
    intro a ha
    let x : {r : SL(2, F) // r.val.trace = (embed d z).val.trace} := ⟨δ,hδ⟩
    obtain ⟨i,_,_,hi,_⟩ := transporter F K d z hz
    have he : i x = orbitalClass τ hl z δ h :=
      (hclass _).mp ((isTorusTransporterClass_iff z δ _).mpr
        ⟨a,ha,(hi x a ha _).mpr rfl⟩)
    refine ⟨i x, ⟨(hi x a ha _).mpr rfl, ?_⟩, fun c hc => (hi x a ha c).mp hc.1⟩
    rw [he]
    exact hp z δ h

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local notation "κ" => quadraticKappa F (Extension d) K
  (Algebra.IsQuadraticExtension.finrank_eq_two F (Extension d)) τ
local notation "hl" => And.left ((And.left localStatement) F d)

theorem readsClassSign_tate :
    ReadsClassSign F K d (HasTorusValue F K (schemeTorus d) κ) := by
  rw [readsClassSign_iff_orbitalClass τ hl]
  intro z δ h
  have hH : IsTorus (schemeTorus d).toGrp :=
    WeilGm.normOne_isTorus_of_finite_separable F (Extension d)
  exact ⟨(existsUnique_hasTorusValue F K (schemeTorus d) hH κ
    (orbitalClass τ hl z δ h)).exists, orbitalClass_pairing τ hl z δ h⟩

namespace Geometric

variable [IsAlgClosed K] {z : Torus d} (hz : z.val.val.im ≠ 0) {u : Fˣ}
  (hu : u ∉ normSubgroup d) (ν : OrbitMeasures z u) (f : SL(2, F) → ℂ)

/-- Weight the geometric rational classes by the local torus pairing with
the nonidentity fixed point of the dual norm-one torus. -/
def tateIntegral (hz : z.val.val.im ≠ 0) (hu : u ∉ normSubgroup d) : ℂ :=
  letI := Finite.of_equiv Bool (twoClasses K hl hz hu)
  kappaOrbitalIntegral _ _ (action_lc F K) (family K hl hz hu ν)
    (pairedWeight K transporter hz (HasTorusValue F K (schemeTorus d) κ)) (test K f)

theorem tateIntegral_eq : tateIntegral τ ν f hz hu = orbitalDifference ν f :=
  kappa_sum K transporter hz _ hl hu ν f (readsClassSign_tate τ)

theorem tateIntegral_change {K' : Type} [Field K'] [Algebra F K'] [IsSepClosure F K']
    [IsAlgClosed K'] (τ' : Extension d →ₐ[F] K') :
    tateIntegral τ ν f hz hu = tateIntegral τ' ν f hz hu := by
  rw [tateIntegral_eq, tateIntegral_eq]

variable (v : AbsoluteValue F ℝ) (L : ℂ) (t : Fˣ) (m : RegularMeasures d u)

theorem transfers_iff_tateIntegral (g : Torus d → ℂ) :
    Transfers f v L t m g ↔ ∀ (w : Torus d) (hw : w.val.val.im ≠ 0),
      g w = normWeight d (t : F) * (baseFactor v L w * tateIntegral τ (m w hw) f hw hu) := by
  simp only [tateIntegral_eq, transfers_iff_difference f v L t hl m hu g]

theorem transfersRoot_iff_tateIntegral (hL : L ^ 2 = normWeight d (-1)) (g : Torus d → ℂ) :
    TransfersRoot f v L t m (genuineEquiv hl g) ↔ ∀ (w : Torus d) (hw : w.val.val.im ≠ 0),
      g w = normWeight d (t : F) * (baseFactor v L w * tateIntegral τ (m w hw) f hw hu) :=
  (transfersRoot_iff f v L t hl m hL g).trans (transfers_iff_tateIntegral τ hu f v L t m g)

theorem transfersAuxiliary_iff_tateIntegral (hL : L ^ 2 = normWeight d (-1))
    (ρ χ : (Extension d)ˣ →* ℂˣ) (θ : Torus d →* ℂˣ) (s : Fˣ) (hχ : IsChi d χ)
    (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1) (g : Torus d → ℂ) :
    TransfersAuxiliary f v L t ρ χ θ s m (auxiliaryComparison ρ hl (genuineEquiv hl g)) ↔
      ∀ (w : Torus d) (hw : w.val.val.im ≠ 0),
        g w = normWeight d (t : F) * (baseFactor v L w * tateIntegral τ (m w hw) f hw hu) :=
  (transfersAuxiliary_iff f v L t ρ χ θ s hl m hχ hθ _).trans
    (transfersRoot_iff_tateIntegral τ hu f v L t m hL g)

end Geometric
end Langlands.Endoscopy.EllipticSL2
