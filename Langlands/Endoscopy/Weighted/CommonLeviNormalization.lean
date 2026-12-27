import Langlands.Endoscopy.Weighted.CommonLeviFactor

/-! # Descent and normalization with the preimage Levi -/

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

/-- The original weighted group factor at a single twist, with the integral representative. -/
theorem compare (ω : P.R.G →* ℂˣ) (hω : ω.comp P.M.subtype = P.L.ω)
    (hn : P.L.NeutralConjugacy) (x : D₀.Classes) (a : (J.refinement i).orbit x) :
    ((ω (D₀.family.classes.g ⟨i,x⟩) : ℂ) * (P.sums j).factor (D₀.family.classes.label ⟨i,x⟩)) *
      (ω ((J.refinement i).transporter x a) : ℂ) =
    (D₁.κ : ℂ) * J.lieFactor C₁ ⟨x,a⟩ := by
  let W₀ : Empty → LieDescentRow.{0,0,0,0,0,0} F := Empty.elim
  let V : ClassDescent D₀.family.classes W₀ :=
    { ω := ω, A := J.refinement, levi := J.levi, κ := fun _ => D₁.κ
      classes := fun _ t => t.elim
      embed := fun _ t => t.elim
      points := fun _ t => t.elim }
  have hm := D₀.family.classes.moved_sourceFactor V hω hn ⟨i,x⟩
  have ht := DFunLike.congr_fun hω (CoveringLevi.MatchedExpansion.leviTransporter (P := P) (J := fun _ : D₀.Twists => D₀.Classes)
        (y := i) (A := J.refinement i) (h := J.levi i) x a)
  exact (congrArg₂ (· * ·) hm (congrArg Units.val ht)).trans (D₁.compare_source x a)

/-- Equality of the two extension values at the initial pair. -/
def EqualLifts (J : D₀.Refined) (i : D₀.Twists) : Prop :=
  P.L.U.target.lift (P.L.q j.val) =
    P.L.U.source.lift (P.L.P.left (B₀.levi.equiv (J.initialPoint i).val) (D₀.torsionPoint i).val)

theorem equalLifts_of_mem
    (hδ : P.L.q j.val ∈ (P.L.U.target.extension D₁.o').coset)
    (hγ : P.L.P.left (B₀.levi.equiv (J.initialPoint i).val) (D₀.torsionPoint i).val ∈
      (P.L.U.source.extension D₁.o).coset) : EqualLifts J i := by
  unfold EqualLifts
  rw [P.L.U.target.lift_eq D₁.ho', P.L.U.source.lift_eq D₁.ho,
    ExtensionData.value_of_mem _ hδ, ExtensionData.value_of_mem _ hγ]

/-- Once the relative constant is one, the extension values give the exact obstruction. -/
theorem one_iff (hr : (D₁.V.pinning r₀).relative = 1) : D₁.κ = 1 ↔ EqualLifts J i := by
  have he : D₁.κ = (P.L.U.target.lift (P.L.q j.val))⁻¹ *
      P.L.U.source.lift (P.L.P.left (B₀.levi.equiv (J.initialPoint i).val)
        (D₀.torsionPoint i).val) := by
    apply Units.ext
    rw [D₁.scalar, hr, one_mul]
  rw [he, inv_mul_eq_one]
  rfl

/-- Calibration on an unramified reference torus with the same Weyl data. -/
structure Calibration where
  reference : MatchedPinning.Reference F
  realization : (D₁.V.pinning r₀).Realization
  common : realization.model.bundle = reference.realization.model.bundle

namespace Calibration
variable {D₁} (N : D₁.Calibration)

include N in
theorem one (hl : EqualLifts J i) : D₁.κ = 1 :=
  (D₁.one_iff (N.reference.normalized N.realization N.common)).mpr hl

include N in
theorem normalized (hl : EqualLifts J i) (ω : P.R.G →* ℂˣ)
    (hω : ω.comp P.M.subtype = P.L.ω) (hn : P.L.NeutralConjugacy)
    (x : D₀.Classes) (a : (J.refinement i).orbit x) :
    ((ω (D₀.family.classes.g ⟨i,x⟩) : ℂ) * (P.sums j).factor (D₀.family.classes.label ⟨i,x⟩)) *
      (ω ((J.refinement i).transporter x a) : ℂ) = J.lieFactor C₁ ⟨x,a⟩ := by
  rw [D₁.compare ω hω hn x a, N.one hl, Units.val_one, one_mul]

end Calibration
end LeviData
end Refined
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
