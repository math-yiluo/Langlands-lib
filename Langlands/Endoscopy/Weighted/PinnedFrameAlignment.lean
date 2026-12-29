import Langlands.Endoscopy.Weighted.PinnedFrameDescent
import Langlands.Endoscopy.Weighted.FrameCoverComparison
import Langlands.Endoscopy.Weighted.CentralizerConjugation

/-! # Alignment of the ambient centralizers at surviving twists -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe a b d e w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

namespace PinnedLevi.GeometricTarget.CompactFamily
open Langlands.Geometry.Building TwistedConjugacy DiagramTwistedPointProof
open DiagramFrame.Logarithm.Parameter.Family

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  {W : GeometricTarget J C} {j : P.L.rows.regular} {hp : D.HasPinning}
  {I : DiagramJordan D (W.point (P.L.q j.val))}
  {x : C.O.diagramLocus (W.point (P.L.q j.val))} {Q : DiagramFrame D}
  {K : W.CompactFamily j hp I x Q} {i : {k // K.pairs.survives k}}
  (S : Common K.realization i)
local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (baseMap F Ω)
local notation "𝔸" => CommAlgCat.of F Ω
local notation "ι₀" => twistRationalMap F D.G
local notation "W₀" => baseChangeCoeffEquiv F Ω D.G

/-- Corrected transporter relative to the chosen integral source. -/
def movement (k : {y // K.pairs.survives y}) : D.G.affinePoints 𝔸 :=
  K.pairs.t k.val * (K.pairs.t i.val)⁻¹ * (S.model k).d

namespace Attached
variable {S} {k l : {y // K.pairs.survives y}} (N : Attached S k) (N' : Attached S l)

private theorem at_one : (space T).left (ι₀ N.point.x) 1 =
    (space T).conj (movement S k)⁻¹ S.source.twist.base := by
  have h := N.coordinate
  rw [K.parameter.residual.origin, C.origin] at h
  rw [h, movement, (S.model k).point, S.source.point]

theorem conjugates : N.point.Conjugates N'.point
    ((W₀).symm (movement S l * (movement S k)⁻¹)) := by
  let y := movement S l * (movement S k)⁻¹
  have he : (space T).left (ι₀ N'.point.x) 1 =
      (space T).conj y⁻¹ ((space T).left (ι₀ N.point.x) 1) := by
    rw [N'.at_one, N.at_one, ← (space T).conj_mul, ← mul_inv_rev]
    unfold y
    rw [inv_mul_cancel_right]
  rw [TwistedSpace.conj, inv_inv, ← (space T).mul_left, (space T).commute,
    (space T).right_eq_left_ad, ← (space T).mul_left] at he
  have hx := ((space T).left_bijective 1).injective he
  change ι₀ N'.point.x = y * ι₀ N.point.x * ((space T).ad 1) y⁻¹ at hx
  rw [map_inv] at hx
  apply (W₀).injective
  rw [map_mul (W₀), map_mul (W₀), baseChangeCoeffEquiv_map, baseChangeCoeffEquiv_rationalExtend,
    baseChangeCoeffEquiv_rationalExtend, ← action_one T, MulEquiv.apply_symm_apply]
  exact (eq_mul_inv_iff_mul_eq.mp hx).symm

private theorem large_square : N.large ≫ N.point.incl =
    S.source.twist.i ≫ (S.model k).c.hom ≫ m := by
  unfold large
  rw [Category.assoc, N.models.square, ← Category.assoc (S.model k).q.hom,
    (S.model k).square, Category.assoc]

private theorem inner : (𝔹).map (S.model k).c.hom =
    (((𝔹).obj D.G).innerIso ((W₀).symm (movement S k))).hom :=
  (S.model k).inner_over D.redG

/-- The two ambient groups agree geometrically over the same rational
neutral group, including the corrections from their integral comparisons. -/
theorem aligned : LeviPreimage.Aligned Ω N.large N'.large := by
  apply (N.conjugates N').aligned
  rw [N.large_square, N'.large_square]
  simp only [Functor.map_comp, Category.assoc, inner, rationalPoints.map_apply]
  rw [← innerIso_hom_comp, ← Category.assoc _ _ ((𝔹).map m), ← innerIso_mul_hom,
    ← map_mul, inv_mul_cancel_right]

end Attached

namespace Descent
variable {S} (R : K.Descent i) {k l : {y // K.pairs.survives y}}
  (N : Attached R.common k) (N' : Attached R.common l)
local notation "M₁" => R.placement.lower

/-- Use the exact same covering group, map and shift at every survivor. -/
theorem common_cover (B : (M₁).Refinement ((M₁).f ≫ N.large)) :
    Nonempty (B.lift.Realization ((M₁).f ≫ N'.large)) := by
  obtain ⟨B'⟩ := R.exists_refinement N'
  exact B.lift.exists_realization ((N.aligned N').restrict (M₁).f) B'.cover

end Descent
end PinnedLevi.GeometricTarget.CompactFamily
end Langlands.Endoscopy.Weighted.Unramified
