import Langlands.Stabilization.Geometric.Descent.PlainStableSupport
import Langlands.Stabilization.Geometric.Descent.StableCentrality
import Langlands.Stabilization.Geometric.Descent.NoncentralRational

/-! # Inversion of the augmented ordinary identity in global descent -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {G : GlobalKGroup F}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}

section Recursion

variable {Z : GlobalCentralTorus G} {χ : Z.Character} {T : GeometricTests χ S}
    {D : DistributionBasis χ S T} (C : CoefficientFamilies.{0,0,0,0} D)

/-- The proper contribution (6.1) in the ordinary coordinate `a`, retaining
 the different preimages of an extended label in the same part. -/
def properCoordinate (a : D.Γ) : ℂ :=
  ∑ x ∈ (C.lowerFibre elliptic a.1).support, C.weight x * C.lower elliptic x.val.1 *
    D.transfer ⟨a.1, x.val.2⟩ a

theorem properCoordinate_of_not_quasi (hn : ¬ G.toMultipleGroup.IsQuasiSplit) (a : D.Γ) :
    C.aEndEll a = properCoordinate C a := by
  rw [CoefficientFamilies.aEndEll, (coefficientRecursion C).2.2.1,
    CoefficientFamilies.expanded, ite_eq_right hn, add_zero]
  rfl

/-- Inversion needs testing only on the extended elliptic ordinary domain.
 Outside it both the proposed and the actual residual vectors have zero
 ordinary contribution, by their support on extended elliptic labels. -/
theorem invert_elliptic_part (hi : C.EllipticInputs) (hq : G.toMultipleGroup.IsQuasiSplit)
    (p : χ.Part S) (u : D.delta p →₀ ℂ)
    (hs : ∀ j ∈ u.support, (⟨p, j⟩ : D.ΔE) ∈ C.ΔEell)
    (he : ∀ i, (⟨p, i⟩ : D.Γ) ∈ C.ΓEell →
      properCoordinate C ⟨p, i⟩ + (∑ j ∈ u.support, u j * D.transfer ⟨p, j⟩ ⟨p, i⟩) =
        C.aEndEll ⟨p, i⟩) : u = C.residualCoordinates elliptic p := by
  have h := (coefficientRecursion C).2.2.2.2.1 hq elliptic p
  apply (h.2 u).mp
  intro i
  rw [← h.1]
  by_cases hm : (⟨p, i⟩ : D.Γ) ∈ C.ΓEell
  · rw [CoefficientFamilies.expanded, ite_eq_left hq]
    exact he i hm
  · have hz (v : D.delta p →₀ ℂ) (hv : ∀ j ∈ v.support, (⟨p, j⟩ : D.ΔE) ∈ C.ΔEell) :
        (∑ j ∈ v.support, v j * D.transfer ⟨p, j⟩ ⟨p, i⟩) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact mul_eq_zero_of_right _ (by_contra fun hn => hm ⟨_, hv j hj, hn⟩)
    have hr : ∀ j ∈ (C.residualCoordinates elliptic p).support,
        (⟨p, j⟩ : D.ΔE) ∈ C.ΔEell := fun j hj =>
      ((coefficientRecursion C).2.2.2.2.2.2 hi).1 ⟨p, j⟩ (Finsupp.mem_support_iff.mp hj)
    rw [(coefficientRecursion C).2.2.1]
    simp only [CoefficientFamilies.expanded, ite_eq_left hq, hz u hs, hz _ hr]

end Recursion

namespace TrivialQuotient.PlainStableRows

variable {U : GeometricTests (globalCharacter G) S} {D : DistributionBasis (globalCharacter G) S U}
    {N : CoefficientFamilies.{0,0,0,0} D} (P : PlainStableRows W N)

/-- The predicted stable part in the supplementary term (6.3), extended
 by zero to the other endoscopic indices. -/
def prediction (b : D.ΔE) : ℂ :=
  if hb : b ∈ N.Δell ∧ D.admissibleΔE b then
    ∑ᶠ d, (P.data ⟨b, hb⟩).singleSummand d
  else 0

theorem prediction_eq (a : {b // b ∈ N.Δell ∧ D.admissibleΔE b}) :
    P.prediction a.val = ∑ᶠ d, (P.data a).singleSummand d := dite_eq_left a.property

theorem prediction_support {b : D.ΔE} (h : P.prediction b ≠ 0) :
    b ∈ N.Δell ∧ D.admissibleΔE b := by
  exact by_contra fun hn => h (dite_eq_right hn)

/-- The ordinary transfer of the proposed stable coefficients on one part. -/
def supplement (a : D.Γ) : ℂ :=
  ∑ᶠ j : D.delta a.1, P.prediction ⟨a.1, j⟩ * D.transfer ⟨a.1, j⟩ a

variable (hf : ∀ p, elliptic.allowed p → ¬ CentralPart (globalExtension G) p →
      (Function.support fun j : D.delta p => P.prediction ⟨p, j⟩).Finite)
    (he : ∀ a ∈ N.ΓEell, D.admissibleΓ a → ¬ CentralΓ (globalExtension G) D a →
      properCoordinate N a + P.supplement a = N.aEndEll a)

set_option maxHeartbeats 700000 in
include hf he in
theorem invert (b : D.ΔE) (ha : D.admissibleΔE b) (hn : ¬ CentralΔE (globalExtension G) D b) :
    N.bEll P.quasi b = P.prediction b := by
  obtain ⟨p, j⟩ := b
  have hp := (((localization D).2.2 P.weyl).2.1 ⟨p, j⟩).mp ha
  have hc : ¬ CentralPart (globalExtension G) p :=
    mt (central_extended_iff_part (q := globalExtension G) (A := D) ⟨p, j⟩).mpr hn
  let u := Finsupp.ofSupportFinite (fun k : D.delta p => P.prediction ⟨p, k⟩) (hf p hp hc)
  have hu : ∀ k ∈ u.support, (⟨p, k⟩ : D.ΔE) ∈ N.ΔEell := fun k hk =>
    (P.prediction_support (Finsupp.mem_support_iff.mp hk)).1.1
  have hu' : u = N.residualCoordinates elliptic p := by
    apply invert_elliptic_part N (W.elliptic P.mem) P.quasi p u hu
    intro i hi
    have had := (((localization D).2.2 P.weyl).1 ⟨p, i⟩).mpr hp
    have hnc : ¬ CentralΓ (globalExtension G) D ⟨p, i⟩ :=
      fun h => hc ⟨D.semisimple ⟨p, i⟩, D.liesOver ⟨p, i⟩, h⟩
    rw [← he _ hi had hnc, supplement]
    have hs : Function.support (fun k : D.delta p =>
        P.prediction ⟨p, k⟩ * D.transfer ⟨p, k⟩ ⟨p, i⟩) ⊆ ↑u.support :=
      fun k hk => Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hk)
    exact congrArg (properCoordinate N ⟨p, i⟩ + ·) (finsum_eq_sum_of_support_subset _ hs).symm
  exact (DFunLike.congr_fun hu' j).symm

include hf he in
/-- The noncentral conclusions of the stable descent theorem come from
 the same inversion. Central stable coordinates are handled separately. -/
theorem valid_of_augmented
    (hc : ∀ a, CentralΔE (globalExtension G) D a.val → SingleStable (P.data a)) : P.Valid := by
  constructor
  · intro a
    by_cases hz : CentralΔE (globalExtension G) D a.val
    · exact hc a hz
    · exact (P.invert hf he a.val a.property.2 hz).trans (P.prediction_eq a)
  · intro b _ hb hn hs
    rw [P.invert hf he b hb hn]
    exact by_contra fun hv => hs (P.prediction_support hv).1

include hf in
/-- Conclude from (6.1) plus (6.3) equal to (6.9). For the quasi-split
 ambient group the identification of (6.9) with the endoscopic coefficient
 uses invariant descent and induction on strictly smaller centralizers. -/
theorem valid_of_rational_sum
    (ih : InductionHypothesis G (EllipticCase.toCoefficientCase ⁻¹' W.cases))
    (hdim : DescendantDimensionStatement.{0})
    (hs : ∀ a ∈ N.ΓEell, D.admissibleΓ a → ¬ CentralΓ (globalExtension G) D a →
      ∃ L : MeasuredSystem (q := globalExtension G) W N a rationalComponentRatio unipotentBounded,
        properCoordinate N a + P.supplement a = L.sum.endoscopicValue)
    (hc : ∀ a, CentralΔE (globalExtension G) D a.val → SingleStable (P.data a)) : P.Valid := by
  apply P.valid_of_augmented hf _ hc
  intro a h ha hn
  obtain ⟨L, he⟩ := hs a h ha hn
  exact he.trans (L.noncentral_of_quasiSplit ih hdim ha hn P.quasi).2.symm

end TrivialQuotient.PlainStableRows
end Langlands.Stabilization.Geometric.Descent
