import Langlands.Ngo.KappaPicardMass

/-! # Weighted Picard masses in centralizer coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open CategoryTheory AlgebraicGeometry MulAction MeasureTheory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard

open QuotientIntegration Counting TwistedCoset GroupoidCardinality Endoscopy.ActionOrbital
open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit

universe u v w t r i l

variable {k : Type i} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {J : CommGroupScheme (Spec (CommRingCat.of k))}
  [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
  (𝓙 : IntegralModel ↥𝒪[k] k J.toGrp) (dt : pointMeasure J)

local notation "R" => rationalPoints J.toGrp
private local instance : TopologicalSpace R := rationalPointTopology k J.X
private local instance : IsTopologicalGroup R := rationalPoint_isTopologicalGroup k J.toGrp
private local instance : T2Space R := rationalPoint_t2Space k J.toGrp
private local instance : MeasurableSpace R := borel _
private local instance : BorelSpace R := ⟨rfl⟩
namespace PicardPresentation

variable {𝓙 dt} (P : PicardPresentation 𝓙 dt)

attribute [local instance] fieldΩ valuationΩ algebraΩ extensionΩ groupΓ topΓ groupB galoisB
  galoisX actionX compatX classes groupG actionY topF groupTopF measF borelF t2F topQ groupTopQ
  measQ borelQ actionM skeleton haarG

local notation "C" => TwistedGroupoid (picardAut 𝓙 P.Ω P.ρ P.hρ) P.τ P.compatM
local notation "s" => picardAut 𝓙 P.Ω P.ρ P.hρ

/-- Keep the full weight in the local mass computation when moving the
measure to the rational stabilizer of the Frobenius model. -/
theorem weighted_mass (hf : GroupoidCardinality.IsFinite C)
    (ω : PicardPoints 𝓙 P.Ω →* ℂˣ) (hω : ∀ a, ω (s a) = ω a)
    (weight : LocallyConstantH1 P.Γ (isotropy P.B P.x) → ℂ)
    (hw : ∀ (b : Transporter P.B P.x) (g : P.G),
      g • (P.f P.x).val = (P.f ⟨b.val • P.x.val, b.property⟩).val →
      ∀ j : stabilizer P.G (P.f P.x).val, g⁻¹ * P.σ g = j.val →
      weight (invariant P.B P.x P.locallyConstant b) =
        (ω (picardProjection 𝓙 P.Ω P.c j) : ℂ)) :
    weightedCard hf (twistWeight s P.τ P.compatM ω hω) =
      (dt.real (𝓙.integralPoints : Set R) : ℂ) *
        kappaOrbitalIntegral P.B P.x P.locallyConstant P.A weight (unitTest P.U) := by
  let := P.haarJ
  have hcomm (a d : stabilizer P.G (P.f P.x).val) : Commute a d := by
    obtain ⟨a, rfl⟩ := P.c.surjective a
    obtain ⟨d, rfl⟩ := P.c.surjective d
    exact (Commute.all a d).map P.c
  let e := stabilizerCoordinates P.x (P.f P.x).val P.E (fun a => P.equivariant a P.x P.x) P.e
  let j := (toIsotropy P.B P.x).comp P.e.toMonoidHom
  obtain ⟨ho, hc, hk⟩ := picardProjection_kernel 𝓙 P.Ω P.σ P.c e P.extension
  have ht := stabilizerCoordinates_conj P.x (P.f P.x).val P.E (fun a => P.equivariant a P.x P.x)
    P.e P.κ P.isotropy_eq j rfl (fun p => (P.f p).val) P.transport
  let := isMulRightInvariant_map e dt
  let := e.isHaarMeasure_map dt
  obtain ⟨_, hsum⟩ := localMass P.Γ P.B P.X P.x P.locallyConstant P.A P.G P.σ P.Y P.θ
    P.compatY P.E P.f P.equivariant P.orbit_iff hcomm P.K P.L P.U P.V P.stableL P.langL
    P.stableV P.integral_iff P.test_iff (PicardPoints 𝓙 P.Ω) s (picardProjection 𝓙 P.Ω P.c)
    (picardProjection_surjective 𝓙 P.Ω P.c)
    (picardProjection_aut 𝓙 P.Ω P.ρ P.hρ P.σ P.c P.conjugate)
    (picardProjection_lang 𝓙 P.Ω P.ρ P.σ P.c P.conjugate P.langJ) P.M P.τ P.compatM P.D
    P.twistD (by
      intro a m
      obtain ⟨a, rfl⟩ := P.c.surjective a
      rw [picardProjection_apply]
      exact P.actionD a m) P.dg (dt.map e) (j.comp e.symm.toMonoidHom)
    P.openK P.compactK P.volumeK ho hc (normalized_map e j P.dg dt P.A P.normalized) (by
      intro b g hg a d hd
      have h := ht b g hg (e.symm a) d hd
      rw [e.apply_symm_apply] at h
      exact h)
  have h := hsum ω hω weight hw
  rw [kernelAt_volume e _ ho dt, hk] at h
  exact h

end PicardPresentation
end Langlands.Ngo.Nonstandard

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit
universe u w t l

attribute [local instance] fieldL algebraL galoisL closedL topL ringL t2L

/-- The formula of §8.2.5 with the pointwise comparison of character values. -/
theorem kappaPicardMass : KappaPicardMassStatement.{u,w,t,l} := by
  intro k _ _ _ _ J _ _ d 𝓙 P
  let : TopologicalSpace (rationalPoints J.toGrp) := rationalPointTopology k J.X
  let : MeasurableSpace (rationalPoints J.toGrp) := borel _
  intro dt _ χ ω hω hw
  exact (P.presentation dt).weighted_mass P.finite ω hω (lieOrbitWeight d χ) hw

end Langlands.Ngo
