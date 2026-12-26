import Langlands.Stabilization.Geometric.Descent.BasisTransport
import Langlands.Stabilization.Geometric.Descent.ProperTransport

/-! # Elliptic coefficients on the two sides of a change of central extension -/

noncomputable section

open Langlands.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange CoefficientFamilies

variable {F : Type} [Field F] [NumberField F] {G H : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {Y : GlobalCentralTorus H}
    {ζ : Z.Character} {ξ : Y.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {U : GeometricTests ξ S}
    {D : DistributionBasis ζ S T} {E : DistributionBasis ξ S U}
    {M : CoefficientSystem.{0,0,0,0} F}

/-- Local basis and transfer data at two settings of one coefficient system.
No identity of trace distributions or coefficients is a field. -/
structure EllipticTransport (M : CoefficientSystem.{0,0,0,0} F)
    (D : DistributionBasis ζ S T) (E : DistributionBasis ξ S U) where
  src : (⟨G, Z, ζ, S, T, D⟩ : GeometricSetting F) ∈ M.settings
  tgt : (⟨H, Y, ξ, S, U, E⟩ : GeometricSetting F) ∈ M.settings
  basis : BasisTransport D E
  proper : ProperTransport M ⟨_, src⟩ ⟨_, tgt⟩ basis.test
  inputs : M.Inputs
  srcMatches : (M.transfers ⟨_, src⟩).Matches
  tgtMatches : (M.transfers ⟨_, tgt⟩).Matches
  quasi : G.toMultipleGroup.IsQuasiSplit ↔ H.toMultipleGroup.IsQuasiSplit
  weyl : ζ.WeylConstant S
  variation : D.LocalVariation elliptic

namespace EllipticTransport

variable (X : EllipticTransport M D E) (b : ∀ t, M.Lower t)

abbrev left : CoefficientFamilies.{0,0,0,0} D :=
  M.families ⟨_, X.src⟩ (b ⟨_, X.src⟩)

abbrev right : CoefficientFamilies.{0,0,0,0} E :=
  M.families ⟨_, X.tgt⟩ (b ⟨_, X.tgt⟩)

variable {b} (hb : M.IsSolution b)

include hb in
theorem support : (X.left b).EllipticInputs ∧ (X.right b).EllipticInputs ∧
    (X.left b).FormSupport elliptic ∧ (X.right b).FormSupport elliptic := by
  have hs := ((coefficientInduction M).2 X.inputs).2 b hb |>.1
  exact ⟨(hs ⟨_, X.src⟩).1, (hs ⟨_, X.tgt⟩).1, ((hs ⟨_, X.src⟩).2 elliptic).1,
    ((hs ⟨_, X.tgt⟩).2 elliptic).1⟩

include hb in
/-- The proper sums agree in each admissible part. -/
theorem proper_eq (p : ζ.Part S) (hp : elliptic.allowed p) :
    (X.left b).properSum elliptic p =
      X.basis.pull p ((X.right b).properSum elliptic (X.basis.part p)) := by
  obtain ⟨_, _, hl, hr⟩ := X.support hb
  exact X.basis.compare X.weyl X.variation
    (properExpansion _ elliptic hl.2.1 hl.2.2).2.1
    (properExpansion _ elliptic hr.2.1 hr.2.2).2.1
    (X.proper.proper X.inputs hb X.srcMatches X.tgtMatches) p hp

private theorem finite_invariant (C : CoefficientFamilies.{0,0,0,0} D)
    (hs : C.FormSupport elliptic) : D.FiniteOnSupports (C.invariantBlocks elliptic) := by
  intro A hA
  apply (hs.1 A hA).subset
  rintro p ⟨hp, hx⟩
  exact ⟨fun h => hp (by simp [invariantBlocks, h]), hx⟩

variable (hI : ∀ f ∈ T.adm, (X.left b).invariantForm elliptic f =
    (X.right b).invariantForm elliptic (X.basis.test f))

include hb hI

theorem invariant_eq (p : ζ.Part S) (hp : elliptic.allowed p) :
    (X.left b).invariantBlocks elliptic p =
      X.basis.pull p ((X.right b).invariantBlocks elliptic (X.basis.part p)) := by
  obtain ⟨_, _, hl, hr⟩ := X.support hb
  exact X.basis.compare X.weyl X.variation (finite_invariant _ hl)
    (finite_invariant _ hr) hI p hp

/-- Coefficient extraction for the invariant identity (2.1). -/
theorem invariant (γ : D.Γ) (ha : D.admissibleΓ γ) :
    (X.left b).aEll γ = (X.right b).aEll (X.basis.invariant γ) := by
  obtain ⟨p, i⟩ := γ
  have hp := ((localization D).2.2 X.weyl).1 _ |>.mp ha
  have he := X.basis.repr_A p ((X.right b).invariantBlocks elliptic (X.basis.part p)) i
  rw [← X.invariant_eq hb hI p hp, invariantBlocks, invariantBlocks,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at he
  exact he

/-- The endoscopic identity (2.3) on the full admissible ordinary basis. -/
theorem endoscopic (γ : D.Γ) (ha : D.admissibleΓ γ) :
    (X.left b).aEndEll γ = (X.right b).aEndEll (X.basis.invariant γ) := by
  by_cases h : G.toMultipleGroup.IsQuasiSplit
  · unfold aEndEll
    rw [((coefficientRecursion (X.left b)).2.2.2.2.1 h _ _).1,
      ((coefficientRecursion (X.right b)).2.2.2.2.1 (X.quasi.mp h) _ _).1]
    exact X.invariant hb hI γ ha
  · obtain ⟨p, i⟩ := γ
    have hp := ((localization D).2.2 X.weyl).1 _ |>.mp ha
    have he := X.basis.repr_A p ((X.right b).properSum elliptic (X.basis.part p)) i
    rw [← X.proper_eq hb p hp] at he
    simp only [aEndEll, endoscopicCoordinates, CoefficientFibre.endoscopicCoeff,
      decide_eq_false h, decide_eq_false (mt X.quasi.mpr h), Bool.false_eq_true,
      ite_false, add_zero]
    exact he

/-- The stable identity (2.4) before any restriction to stable labels. -/
theorem stable (h : G.toMultipleGroup.IsQuasiSplit) (δ : D.ΔE) (ha : D.admissibleΔE δ) :
    (X.left b).bEll h δ = (X.right b).bEll (X.quasi.mp h) (X.basis.endoscopic δ) := by
  obtain ⟨p, i⟩ := δ
  have hp := ((localization D).2.2 X.weyl).2.1 _ |>.mp ha
  have he := X.basis.repr_B p
    ((X.right b).invariantBlocks elliptic (X.basis.part p) -
      (X.right b).properSum elliptic (X.basis.part p)) i
  rw [map_sub (X.basis.pull p), ← X.invariant_eq hb hI p hp, ← X.proper_eq hb p hp] at he
  exact he

end EllipticTransport
end Langlands.Stabilization.Geometric.Descent
