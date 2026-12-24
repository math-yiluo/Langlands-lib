import Langlands.Endoscopy.EllipticSL2.ComparisonTests
import Langlands.Endoscopy.EllipticSL2.PadicRegular

/-! # Elliptic p-adic transfer on the genuine and auxiliary test spaces -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

attribute [local instance] LocalGalois.localNormedField torus_isTopologicalGroup
attribute [local instance high] torusTopology

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  LocalFieldTopology.totallyDisconnectedSpace

private local instance (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]

section OneTorus

variable {d : F.Carrier} [Fact (¬ IsSquare d)] [MeasurableSpace (Torus d)]
  (dt : Measure (Torus d)) (ψ : NontrivialAdditiveCharacter F) (t : F.Carrierˣ)
  {ρ : (Extension d)ˣ →* ℂˣ} (hρ : Continuous ρ)

/-- Transfer to genuine Schwartz–Bruhat functions on the elliptic root cover. -/
def padicGenuineTransfer : SchwartzBruhat (SL(2, F.Carrier)) →ₗ[ℂ] genuineTests d :=
  (genuineTestsEquiv (localStatement.1 F.Carrier d).1).toLinearMap.comp
    (padicTransfer d ψ μ dt t)

/-- Transfer to auxiliary tests of inverse central character `lambdaOne ρ`. -/
def padicAuxiliaryTransfer (hρ : Continuous ρ) :
    SchwartzBruhat (SL(2, F.Carrier)) →ₗ[ℂ] auxiliaryTests ρ :=
  (auxiliaryTestsEquiv (auxiliaryCharacter_isLocallyConstant hρ)).toLinearMap.comp
    (padicTransfer d ψ μ dt t)

variable (f : SchwartzBruhat (SL(2, F.Carrier)))

theorem padicTransfer_comparison :
    testComparison (auxiliaryCharacter_isLocallyConstant hρ) (localStatement.1 F.Carrier d).1
      (padicGenuineTransfer μ dt ψ t f) = padicAuxiliaryTransfer μ dt ψ t hρ f :=
  testComparison_genuineTestsEquiv _ _ _

variable {u : F.Carrierˣ} (hu : u ∉ normSubgroup d) {m : RegularMeasures d u}
  (h : ∀ z hz, CompatibleOrbits μ dt (m z hz))

set_option maxHeartbeats 800000 in
include hu h in
theorem transfersRoot_iff_eq_padicGenuineTransfer (G : genuineTests d) :
    TransfersRoot f (residueNormalizedAbsoluteValue F.Carrier) (padicLambda d ψ) t m G.val ↔
      G = padicGenuineTransfer μ dt ψ t f := by
  let e := genuineTestsEquiv (localStatement.1 F.Carrier d).1
  have he : (e (e.symm G)).val = G.val := congrArg Subtype.val (e.apply_symm_apply G)
  rw [← he]
  exact (transfersRoot_iff_eq_padicTransfer ψ μ dt t hu h f (e.symm G)).trans
    e.symm_apply_eq

include hu h in
theorem transfersAuxiliary_iff_eq_padicAuxiliaryTransfer (A : auxiliaryTests ρ)
    (χ : (Extension d)ˣ →* ℂˣ) (θ : Torus d →* ℂˣ) (s : F.Carrierˣ) (hχ : IsChi d χ)
    (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1) :
    TransfersAuxiliary f (residueNormalizedAbsoluteValue F.Carrier) (padicLambda d ψ) t ρ χ θ s m
      A.val ↔ A = padicAuxiliaryTransfer μ dt ψ t hρ f := by
  let e := auxiliaryTestsEquiv (auxiliaryCharacter_isLocallyConstant hρ)
  obtain ⟨g,rfl⟩ := e.surjective A
  change TransfersAuxiliary _ _ _ _ _ _ _ _ _ (auxiliaryLift ρ g.val) ↔
    e g = e (padicTransfer d ψ μ dt t f)
  rw [e.injective.eq_iff, ← auxiliaryComparison_lift (localStatement.1 F.Carrier d).1]
  exact transfersAuxiliary_iff_eq_padicTransfer ψ μ dt t hu h f g ρ χ θ s hχ hθ

private theorem exists_lift_iff {U V W : Type*} (L : U → V) (K : U → W) (e : V → W)
    (he : Function.Bijective e) (hK : ∀ f, K f = e (L f))
    (P : W → Prop) (hP : ∀ g, P (e g) ↔ ∃ f, L f = g) (w : W) :
    (∃ f, K f = w) ↔ P w := by
  obtain ⟨g, rfl⟩ := he.surjective w
  rw [hP]
  exact exists_congr fun f => by rw [hK, he.injective.eq_iff]

variable [dt.IsHaarMeasure]

set_option maxHeartbeats 1500000 in
theorem mem_range_padicGenuineTransfer (G : genuineTests d) :
    G ∈ LinearMap.range (padicGenuineTransfer μ dt ψ t) ↔
      ∀ q, G.val.val q⁻¹ = G.val.val q := by
  let e := genuineTestsEquiv (localStatement.1 F.Carrier d).1
  rw [LinearMap.mem_range]
  refine exists_lift_iff (padicTransfer d ψ μ dt t) (padicGenuineTransfer μ dt ψ t) e
    e.bijective (fun _ => rfl) (fun g => ∀ q, g.val.val q⁻¹ = g.val.val q) ?_ G
  intro g
  rw [← LinearMap.mem_range, range_padicTransfer]
  exact genuineTestsEquiv_even_iff (localStatement.1 F.Carrier d).1 g

theorem mem_range_padicAuxiliaryTransfer (A : auxiliaryTests ρ) :
    A ∈ LinearMap.range (padicAuxiliaryTransfer μ dt ψ t hρ) ↔
      ∀ y, A.val.val y⁻¹ * (ρ y : ℂ) ^ 2 = A.val.val y := by
  let e := auxiliaryTestsEquiv (auxiliaryCharacter_isLocallyConstant hρ)
  rw [LinearMap.mem_range]
  refine exists_lift_iff (padicTransfer d ψ μ dt t) (padicAuxiliaryTransfer μ dt ψ t hρ) e
    e.bijective (fun _ => rfl) (fun g => ∀ y, g.val.val y⁻¹ * (ρ y : ℂ) ^ 2 = g.val.val y) ?_ A
  intro g
  rw [← LinearMap.mem_range, range_padicTransfer]
  exact auxiliaryTestsEquiv_even_iff _ g

end OneTorus

end Langlands.Endoscopy.EllipticSL2
