import Langlands.Stabilization.Local.WeightedPadic.TemperedTraceInputs

/-! # The local trace kernel on the elliptic locus -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F)

/-- Central rational points fixed by the twisting automorphism. -/
def fixedCenter : Subgroup (rationalPoints M.G) :=
  Subgroup.center _ ⊓ (rationalTwist M.α).centralizer 1

omit [CharZero F] in
theorem fixedCenter_fixed {z : rationalPoints M.G} (hz : z ∈ fixedCenter M) :
    rationalPoints.mapEquiv M.α z = z := by
  have he : z⁻¹ * 1 * rationalPoints.mapEquiv M.α z = 1 := hz.2
  rw [mul_one, inv_mul_eq_one] at he
  exact he.symm

omit [CharZero F] in
theorem fixedCenter_le (y : rationalPoints M.G) :
    fixedCenter M ≤ (rationalTwist M.α).centralizer y := by
  intro z hz
  change z⁻¹ * y * rationalPoints.mapEquiv M.α z = y
  rw [fixedCenter_fixed M hz, mul_assoc, Subgroup.mem_center_iff.mp hz.1 y, inv_mul_cancel_left]

theorem fixedCenter_le_ker (hM : AdmissibleCharacter M) : fixedCenter M ≤ M.D.ω.ker :=
  fun z hz => hM.2 z hz.1 (fixedCenter_fixed M hz)

/-- The first test is conjugated. The second is evaluated along the twisted orbit. -/
def ellipticKernel (h f : SchwartzBruhat (rationalPoints M.G))
    (q : LeftQuotient (fixedCenter M)) (y : rationalPoints M.G) : ℂ :=
  star (h y) * weightedOrbit (rationalTwist M.α) y (fixedCenter_le M y) M.D.ω f q
end

/-- Openness of the strongly regular elliptic locus. -/
def OpenElliptic : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    IsOpen (locus M)

/-- Elliptic stabilizers are compact modulo the fixed center. -/
def CompactEllipticStabilizers : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    ∀ p : Regular M.α, EllipticAt M.α p.val →
      IsCompact (leftQuotientMap (fixedCenter M) ''
        ((rationalTwist M.α).centralizer p.val : Set _))

/-- Spectral expansion of the integrated kernel when truncation is unnecessary. -/
def EllipticKernelExpansion : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M → ∃ m : OrbitMeasure M.D.dg (fixedCenter M),
      ∀ h : SchwartzBruhat (rationalPoints M.G), Function.support h ⊆ locus M →
        ∃ (I : Type) (_ : MeasurableSpace I) (dm : Measure I) (a : I → ℂ)
          (π : I → TemperedOmega.{u} M),
          ∀ f, HasCompactSupport (Function.uncurry (ellipticKernel M h f)) →
            Integrable (fun i => a i * (π i).trace f) dm ∧
              (∫ q, ∫ y, ellipticKernel M h f q y ∂M.D.dg ∂m.ν) =
                ∫ i, a i * (π i).trace f ∂dm

/-- Pass from the kernel formula to the normalized orbital pairing. -/
def EllipticKernelReduction : Prop :=
  OpenElliptic → CompactEllipticStabilizers → EllipticKernelExpansion.{u} → EllipticPairing.{u}

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
