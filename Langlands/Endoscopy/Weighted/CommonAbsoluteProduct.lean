import Langlands.Endoscopy.Weighted.CommonLeviFactor
import Langlands.Endoscopy.Weighted.DiagramErrata

/-! # The absolute product and the type three correction on a surviving class -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 2200000

namespace CommonTwists
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)

open Principal TorusAbelianization LocalDuality GeometricIntegralForms LatticeExponential
open scoped GroupScheme.Lie.FieldLie
set_option maxRecDepth 4096
open GeometricLie StableOrbit LeviCoverIndexProof

open CoveringLevi SimultaneousTransfer

namespace Refined
variable {D₀} (J : D₀.Refined) {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  (C₁ : J.toShift.shifted.PinnedChart T₀) (r₀ : C₁.RootConditions) (i : D₀.Twists)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

namespace LeviData
variable {J C₁ r₀ i} (D₁ : J.LeviData C₁ r₀ i)
open RootCharacter
local notation "E₀" => D₁.V.pinning r₀
local notation "R₀" => C₁.matchedRoots r₀

/-- A geometric transporter lying over the chosen rational class. -/
def geometricTransporter (x : D₀.Classes) :=
  (D₁.projection.pinning_point r₀ D₁.split x).choose

theorem endpoint (x : D₀.Classes) :
    (extend Ω D₀.upper.group ((J.refinement i).pr ((J.refinement i).X x))).val =
      (D₁.geometricTransporter x).val • (extend Ω D₀.upper.group J.X₀).val :=
  (D₁.projection.pinning_point r₀ D₁.split x).choose_spec.1

/-- Pinning at the moved class, in the torus coordinates of the initial point. -/
def classPin (x : D₀.Classes) := (E₀).i.pinAt (E₀).ct (D₁.geometricTransporter x)

theorem classPin_point (x : D₀.Classes) :
    D₁.projection.point (D₀.family.classes.source ⟨i,x⟩) =
      (E₀).B.left ((D₁.classPin x).ad (D₁.classPin x).ν) (D₁.classPin x).e :=
  (D₁.projection.pinning_point r₀ D₁.split x).choose_spec.2

/-- Mœglin–Waldspurger absolute product, including the two actual lift values. -/
def absoluteProduct (x : D₀.Classes) : ℂˣ :=
  mwAbsolute (E₀).Q (D₁.classPin x) (E₀).Z (R₀).q.factor ((R₀).R.value ((R₀).m.ε * (R₀).m.g))
    ((R₀).q.regular (R₀).m.regular) (P.L.U.target.lift (P.L.q j.val))
    (P.L.U.source.lift (D₀.family.classes.source ⟨i,x⟩))

/-- The coefficient at this class computes the absolute product. -/
theorem sourceFactor_absolute (x : D₀.Classes) :
    D₀.family.classes.sourceFactor ⟨i,x⟩ = (D₁.absoluteProduct x : ℂ) := by
  obtain ⟨k, hk⟩ := D₀.family.classes.diagram_source ⟨i,x⟩
  rw [D₀.family.classes.sourceFactor_eq _ k hk, D₁.pin k _ hk _ (D₁.classPin_point x),
    absoluteProduct, classPin, mwAbsolute]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
  ring

/-- The corrected explicit root product with the same two lifts and cochains. -/
def correctedProduct (x : D₀.Classes) : ℂˣ :=
  correctedAbsolute (E₀).Q (D₁.classPin x) (E₀).Z (R₀).q.factor ((R₀).R.value ((R₀).m.ε * (R₀).m.g))
    ((R₀).q.regular (R₀).m.regular) (P.L.U.target.lift (P.L.q j.val))
    (P.L.U.source.lift (D₀.family.classes.source ⟨i,x⟩))

/-- The correction is independent of the rational class in the twist. -/
theorem product_eq (x : D₀.Classes) : D₁.absoluteProduct x =
    D₁.correctedProduct x * typeThreeUnit (R₀).q.factor :=
  (div_mul_cancel (D₁.absoluteProduct x) (typeThreeUnit (R₀).q.factor)).symm

theorem corrected_iff (x : D₀.Classes) : D₁.correctedProduct x = D₁.absoluteProduct x ↔
    typeThreeCorrection (R₀).q.factor = 1 :=
  correctedAbsolute_eq_mw_iff (E₀).Q (D₁.classPin x) (E₀).Z (R₀).q.factor
    ((R₀).R.value ((R₀).m.ε * (R₀).m.g)) ((R₀).q.regular (R₀).m.regular)
    (P.L.U.target.lift (P.L.q j.val)) (P.L.U.source.lift (D₀.family.classes.source ⟨i,x⟩))

/-- Expanded corrected formula, retaining the compensating type three term. -/
theorem absoluteProduct_eq (x : D₀.Classes) : (D₁.absoluteProduct x : ℂ) =
    correctedDeltaII (R₀).q.factor ((R₀).R.value ((R₀).m.ε * (R₀).m.g)) *
    typeThreeCorrection (R₀).q.factor *
    (((P.L.U.target.lift (P.L.q j.val))⁻¹ * P.L.U.source.lift (D₀.family.classes.source ⟨i,x⟩) *
      ((E₀).Q.pair (D₁.classPin x).representative (E₀).Z.representative)⁻¹ : ℂˣ) : ℂ) :=
  mwAbsolute_corrected (E₀).Q (D₁.classPin x) (E₀).Z (R₀).q.factor
    ((R₀).R.value ((R₀).m.ε * (R₀).m.g)) ((R₀).q.regular (R₀).m.regular) _ _

end LeviData
end Refined
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
