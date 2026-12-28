import Langlands.Endoscopy.Weighted.CommonLeviNormalization
import Langlands.Endoscopy.Weighted.LeviPinningReduction
import Langlands.Endoscopy.Weighted.LeviWallReduction

/-! # Normalization by reference words on the reduced covering Levi -/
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

open groupCohomology
set_option maxRecDepth 7000

/-- The matching used in the wall comparison is on the derived cover of
the Levi. The point, shift and class representative stay fixed. -/
def reducedPinning (R₃ : D₁.V.data.Reduction) : CoveringLevi.MatchedPinning (C₁.matchedRoots r₀) :=
  R₃.reduced D₁.V.f D₁.V.square (j := J.schemeInclusion i) rfl D₁.V.closed r₀

theorem reduced_relative (R₃ : D₁.V.data.Reduction) :
    (D₁.V.pinning r₀).relative = (D₁.reducedPinning R₃).relative :=
  R₃.relative D₁.V.f D₁.V.square (j := J.schemeInclusion i) rfl D₁.V.closed r₀

/-- Compare the two pairs of original words at the reference actions
once the ambient pinning has been restricted to the Levi. -/
structure WallCalibration where
  reduction : D₁.V.data.Reduction
  [normal : Normal F (C₁.matchedRoots r₀).K]
  [alg : Algebra (C₁.matchedRoots r₀).K Ω]
  [tower : IsScalarTower F (C₁.matchedRoots r₀).K Ω]
  [finiteD : Fintype (C₁.matchedRoots r₀).D.I]
  [finiteG : Fintype (C₁.matchedRoots r₀).G.I]
  coeff : Type
  [group : CommGroup coeff]
  [act : MulDistribMulAction (D₁.reducedPinning reduction).W coeff]
  invariant : H2 (Rep.ofMulDistribMulAction (D₁.reducedPinning reduction).W coeff) →+ Additive ℂˣ
  words : (D₁.reducedPinning reduction).WallPinning invariant
  roots : CoveringLevi.MatchedRoots F
  [normal₀ : Normal F roots.K]
  [alg₀ : Algebra roots.K Ω]
  [tower₀ : IsScalarTower F roots.K Ω]
  [finiteD₀ : Fintype roots.D.I]
  [finiteG₀ : Fintype roots.G.I]
  reference : CoveringLevi.MatchedPinning roots
  [act₀ : MulDistribMulAction reference.W coeff]
  invariant₀ : H2 (Rep.ofMulDistribMulAction reference.W coeff) →+ Additive ℂˣ
  referenceWords : reference.WallPinning invariant₀
  unramified : reference.UnramifiedData
  comparison : words.pair.Comparison referenceWords.pair

namespace WallCalibration
variable {D₁} (V₀ : D₁.WallCalibration)
include V₀

/-- The relative constant on the original ambient square is one. -/
theorem relative : (D₁.V.pinning r₀).relative = 1 := by
  let := V₀.normal
  let := V₀.alg
  let := V₀.tower
  let := V₀.finiteD
  let := V₀.finiteG
  let := V₀.group
  let := V₀.act
  let := V₀.normal₀
  let := V₀.alg₀
  let := V₀.tower₀
  let := V₀.finiteD₀
  let := V₀.finiteG₀
  let := V₀.act₀
  exact (D₁.reduced_relative V₀.reduction).trans
    (V₀.words.normalized V₀.referenceWords V₀.comparison V₀.unramified)

theorem scalar : D₁.κ = (P.L.U.target.lift (P.L.q j.val))⁻¹ *
    P.L.U.source.lift (P.L.P.left (B₀.levi.equiv (J.initialPoint i).val)
      (D₀.torsionPoint i).val) := by
  apply Units.ext
  rw [D₁.scalar,V₀.relative,one_mul]

theorem one_iff : D₁.κ = 1 ↔ EqualLifts J i := D₁.one_iff V₀.relative

/-- Both sides use the orbit argument of the given refinement. -/
theorem normalized (hl : EqualLifts J i) (ω : P.R.G →* ℂˣ)
    (hω : ω.comp P.M.subtype = P.L.ω) (hn : P.L.NeutralConjugacy)
    (x : D₀.Classes) (a : (J.refinement i).orbit x) :
    ((ω (D₀.family.classes.g ⟨i,x⟩) : ℂ) * (P.sums j).factor (D₀.family.classes.label ⟨i,x⟩)) *
      (ω ((J.refinement i).transporter x a) : ℂ) = J.lieFactor C₁ ⟨x,a⟩ := by
  rw [D₁.compare ω hω hn x a,V₀.one_iff.mpr hl,Units.val_one,one_mul]

end WallCalibration
end LeviData
end Refined
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
