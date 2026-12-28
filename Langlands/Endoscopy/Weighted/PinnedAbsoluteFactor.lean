import Langlands.Endoscopy.Weighted.PinnedDiagramPairs
import Langlands.Endoscopy.Weighted.CommonAbsoluteExtension

/-! # Absolute factors on the rational diagram locus -/

noncomputable section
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

local notation "Δ₀" => C.O.diagramLocus (W.point (P.L.q j.val))

/-- Remove the common scale and the reciprocal component index from
the original coefficient at an actual point of the diagram locus. -/
def absoluteFactor (δ : Δ₀) : ℂ :=
  let x := W.leviPoint j hp δ
  P.L.U.value (P.L.q j.val) x *
    ((P.L.U.neutral (P.L.P.ad x)).relIndex (P.L.P.centralizer x) : ℂ) / (P.L.U.scale : ℂ)

/-- Any diagram for this point computes the same absolute product. -/
theorem absoluteFactor_eq (δ : Δ₀) (k : P.L.Diagram)
    (hk : P.L.U.diagram k (P.L.q j.val) (W.leviPoint j hp δ)) :
    W.absoluteFactor j hp δ =
      (P.L.U.adjointFactor k (P.L.P.ad (W.leviPoint j hp δ)) : ℂ) *
      (P.L.U.source.lift (W.leviPoint j hp δ) : ℂ) / (P.L.U.target.lift (P.L.q j.val) : ℂ) := by
  have hi : ((P.L.U.neutral (P.L.P.ad (W.leviPoint j hp δ))).relIndex
      (P.L.P.centralizer (W.leviPoint j hp δ)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (P.L.U.index_spec _ _ _ hk).2
  dsimp only [absoluteFactor]
  rw [P.L.U.formula k _ _ hk, mul_assoc _ _ (_ : ℂ), inv_mul_cancel₀ hi, mul_one,
    mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ (Units.ne_zero P.L.U.scale)]

include row in
theorem absoluteFactor_ne (δ : Δ₀) : W.absoluteFactor j hp δ ≠ 0 := by
  obtain ⟨k, hk⟩ := row.test _ (W.leviPoint_spec j hp δ).2
  rw [W.absoluteFactor_eq j hp δ k hk]
  exact div_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) (Units.ne_zero _)

variable {W j hp} {Q : DiagramJordan D (W.point (P.L.q j.val))}
  {Z : W.PositionedDiagram j Q}

namespace PositionedDiagram.Matching
open CoveringLevi
variable (S : Z.Matching hp)
local notation "D₀" => S.descent.covered.matching.twists
local notation "R₀" => S.descent.covered.refined

/-- The exponential product used for counting is the same source point
as the conjugate used in evaluating the group factor. -/
theorem source_phi (q : Σ _ : (D₀).Twists, (D₀).Classes) :
    W.leviPoint j hp (S.phi ((R₀).pairEquiv q)) = (D₀).family.classes.source q := by
  rw [S.leviPoint_phi]
  apply P.L.injective
  exact ((R₀).incl_leviPhi _).trans
    (((R₀).phi_pairEquiv q).trans ((D₀).family.classes.incl_source q).symm)

theorem absoluteFactor_phi (q : Σ _ : (D₀).Twists, (D₀).Classes) :
    W.absoluteFactor j hp (S.phi ((R₀).pairEquiv q)) = (D₀).family.classes.sourceFactor q := by
  dsimp only [absoluteFactor]
  rw [S.source_phi]
  rfl

/-- The comparison on the actual diagram product with the ambient
weight evaluated at the transporter of the very same orbit representative. -/
theorem compare_phi {R₁ : (D₀).Refined} {T₁ : CommGroupScheme (Spec (CommRingCat.of F))}
    {C₁ : R₁.toShift.shifted.PinnedChart T₁} {r₀ : C₁.RootConditions} {i : (D₀).Twists}
    (D₁ : R₁.LeviData C₁ r₀ i) (ω : P.R.G →* ℂˣ) (hω : ω.comp P.M.subtype = P.L.ω)
    (x : (D₀).Classes) (a : (R₁.refinement i).orbit x) :
    W.absoluteFactor j hp (S.phi ((R₀).pairEquiv ⟨i,x⟩)) *
      (ω ((R₁.refinement i).transporter x a) : ℂ) =
    (D₁.κ : ℂ) * R₁.lieFactor C₁ ⟨x,a⟩ := by
  have ht := DFunLike.congr_fun hω (MatchedExpansion.leviTransporter
    (P := P) (J := fun _ : (D₀).Twists => (D₀).Classes) (y := i)
    (A := R₁.refinement i) (h := R₁.levi i) x a)
  exact (congrArg₂ (· * ·) (S.absoluteFactor_phi ⟨i,x⟩) (congrArg Units.val ht)).trans
    (D₁.compare_source x a)

end PositionedDiagram.Matching
end GeometricTarget
end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified
