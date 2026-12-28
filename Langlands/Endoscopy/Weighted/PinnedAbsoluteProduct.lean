import Langlands.Endoscopy.Weighted.PinnedAbsoluteFactor
import Langlands.Endoscopy.Weighted.CommonAbsoluteProduct

/-! # The explicit group product on the positioned diagram -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CoveringLevi.MatchedRoots
open CharZeroLocalField RootCharacter
open scoped ValuativeRel

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (R : MatchedRoots F)

/-- Only the doubled rows enter the type three correction. -/
def UnramifiedDoubled : Prop :=
  ∀ i, (R.q.factor i).kind = .doubled → ∀ u : R.R.rootField i, ‖u‖ = 1 → R.q.χ i u = 1

/-- Odd residue characteristic makes two a unit in every root field. -/
theorem typeThree_eq_one (h : R.UnramifiedDoubled) : typeThreeCorrection R.q.factor = 1 := by
  apply Finset.prod_eq_one
  intro i _
  unfold RootFactor.correction
  split
  · next hi =>
      have hp : ‖(residueChar F : R.R.rootField i)‖ < 1 := by
        have he : ‖(residueChar F : R.R.rootField i)‖ = ‖(residueChar F : R.K)‖ :=
          congrArg (fun z : R.K => ‖z‖) (map_natCast (R.R.rootField i).val (residueChar F))
        exact he.trans_lt (R.m.hexp F R.K R.m.continuous R.S R.m.split R.m.bound).1
      let : IsUltrametricDist (R.R.rootField i) := IsUltrametricDist.subtype _
      apply h i hi
      simpa using norm_natCast_eq_one_of_not_dvd hp (Nat.not_dvd_of_pos_of_lt (by decide) R.odd)
  · rfl

end Langlands.Endoscopy.Weighted.CoveringLevi.MatchedRoots

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures
open DiagramUnramifiedCharts

attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

universe a b d e v w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

namespace PinnedLevi
open Langlands.Geometry.Building TwistedConjugacy
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

namespace GeometricTarget
open CentralProjection Nonstandard RationalLie

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  (W : GeometricTarget J C) (j : P.L.rows.regular)

local notation "γ₀" => W.point (P.L.q j.val)
variable (hp : D.HasPinning) (row : W.Row j)

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

variable {W j hp} {Q : DiagramJordan D (W.point (P.L.q j.val))}
  {Z : W.PositionedDiagram j Q}

namespace PositionedDiagram.Matching
open CoveringLevi
variable (S : Z.Matching hp)
local notation "D₀" => S.descent.covered.matching.twists
local notation "R₀" => S.descent.covered.refined
open RootCharacter

variable {R₁ : S.descent.covered.matching.twists.Refined}
  {T₁ : CommGroupScheme (Spec (CommRingCat.of F))}
  {C₁ : R₁.toShift.shifted.PinnedChart T₁} {r₀ : C₁.RootConditions}
  {i : S.descent.covered.matching.twists.Twists} (D₁ : R₁.LeviData C₁ r₀ i)
local notation "R₂" => C₁.matchedRoots r₀

/-- The absolute group factor at the rational product is the explicit
Mœglin–Waldspurger product with both actual lifts. -/
theorem mw_phi (x : (D₀).Classes) :
    W.absoluteFactor j hp (S.phi ((R₀).pairEquiv ⟨i,x⟩)) = (D₁.absoluteProduct x : ℂ) :=
  (S.absoluteFactor_phi ⟨i,x⟩).trans (D₁.sourceFactor_absolute x)

/-- The type three multiplier belongs to the matching torus and is independent
of the class and of the orbit representative in its fibre. -/
theorem corrected_phi (x : (D₀).Classes) :
    W.absoluteFactor j hp (S.phi ((R₀).pairEquiv ⟨i,x⟩)) =
      (D₁.correctedProduct x : ℂ) * typeThreeCorrection (R₂).q.factor :=
  (S.mw_phi D₁ x).trans (congrArg Units.val (D₁.product_eq x))

private theorem correction_test {v : ℂ} {a b : ℂˣ} (h : v = (b : ℂ)) :
    (a : ℂ) = v ↔ a = b :=
  ⟨fun e => Units.ext (e.trans h), fun e => (congrArg Units.val e).trans h.symm⟩

theorem corrected_phi_iff (x : (D₀).Classes) :
    (D₁.correctedProduct x : ℂ) = W.absoluteFactor j hp (S.phi ((R₀).pairEquiv ⟨i,x⟩)) ↔
      typeThreeCorrection (R₂).q.factor = 1 :=
  (correction_test (a := D₁.correctedProduct x) (S.mw_phi D₁ x)).trans (D₁.corrected_iff x)

theorem corrected_phi_of_unramified (h : (R₂).UnramifiedDoubled) (x : (D₀).Classes) :
    W.absoluteFactor j hp (S.phi ((R₀).pairEquiv ⟨i,x⟩)) = (D₁.correctedProduct x : ℂ) :=
  ((S.corrected_phi_iff D₁ x).mpr ((R₂).typeThree_eq_one h)).symm

/-- The comparison retaining the correction even for ramified root characters. -/
theorem corrected_compare (ω : P.R.G →* ℂˣ) (hω : ω.comp P.M.subtype = P.L.ω)
    (x : (D₀).Classes) (a : (R₁.refinement i).orbit x) :
    ((D₁.correctedProduct x : ℂ) * typeThreeCorrection (R₂).q.factor) *
      (ω ((R₁.refinement i).transporter x a) : ℂ) = (D₁.κ : ℂ) * R₁.lieFactor C₁ ⟨x,a⟩ :=
  (congrArg (fun c : ℂ => c * (ω ((R₁.refinement i).transporter x a) : ℂ))
    (S.corrected_phi D₁ x).symm).trans (S.compare_phi D₁ ω hω x a)

end PositionedDiagram.Matching
end GeometricTarget
end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified
