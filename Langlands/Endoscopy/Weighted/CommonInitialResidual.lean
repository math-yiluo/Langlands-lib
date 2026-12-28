import Langlands.Endoscopy.Weighted.CommonCoverExponential
import Langlands.Endoscopy.Weighted.CommonAmbientLift
import Langlands.Endoscopy.Weighted.CentralResidual
import Langlands.Endoscopy.Weighted.CoverReductionProof
import Langlands.Endoscopy.Weighted.CentralizerHeightSide

/-! # Integrality after removing the covering exponential at the initial point -/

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
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 200000

open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] twistedLeviTopology

open CentralizerArrangement.CoverCells.Heights
open scoped GroupScheme.Lie.FieldLie RationalLie
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra centralizerFinite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096


namespace CommonTwists
universe w
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y₀ : Type w} {A₀ : TwistedSpace (rationalPoints G) Y₀} {U₀ : TwistedUnit A₀}
  {f : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {M₀ : TwistedLeviModel A₀ U₀ f} {E : TwistChart U₀ V}
namespace Attached
variable {D₀} {i : D₀.Twists} (N : D₀.Attached M₀ E i) (J : D₀.Refined)
namespace CoverMap
variable {N} (U₁ : N.CoverMap)

include U₁ in
/-- The initial rational exponential lifts to an exponential on the connected
    centralizer. Compare the images by uniqueness in the ambient group. -/
theorem initial_exponential : ∃ u : rationalPoints N.point.D,
    IsLieExponential N.point.D (Lie.targetMapLinear N.small F J.toShift.shifted.basePoint) u ∧
    rationalPoints.map N.point.incl u = rationalPoints.map f (J.initialPoint i).val := by
  have := D.redG.smooth
  have : IsAffine D.G.X.left := isAffine_of_isAffineHom D.G.X.hom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine N.point.D.X.left := isAffine_of_isAffineHom N.point.D.X.hom
  have hD := U₁.cv.isCover.isConnectedReductive
  have hn := N.shifted_nilpotent J
  obtain ⟨u, hu⟩ := ((localExponential F N.point.D hD N.point.bound).1 _ hn).1.exists
  refine ⟨u, hu, ?_⟩
  have he : IsLieExponential D.G (Lie.targetMapLinear (J.schemeInclusion i) F
      J.toShift.shifted.basePoint) (J.initialPoint i).val := by
    apply And.right (((diagramGeometricExp D.G inferInstance).2.2 D.redG (D.levi_bound M₀)).1 _ _ |>.mp ?_)
    exact (B₀.parameter.E.graph _ _).mpr ⟨J.initial_domain i, (J.initialPoint i).property.symm⟩
  apply ((localExponential F G M₀.isConnectedReductive_ambient M₀.bound).1 _
    (hn.map N.point.incl)).1.unique (hu.map N.point.incl)
  rw [← DiagramLeviCoverProof.targetMapLinear_comp, N.square, ← Category.assoc,
    DiagramLeviCoverProof.targetMapLinear_comp]
  exact he.map f

include U₁ in
/-- An integral representative modulo the image of the covering Levi, even when
    the initial point itself is outside the integral model. -/
theorem exists_integral_residual
    (hc : ∀ z : Space N.point.D, ⁅Lie.targetMapLinear N.small F J.Z₀, z⁆ = 0) :
    ∃ v : rationalPoints D₀.upper.group, (J.initialPoint i).val *
      rationalPoints.map (D₀.shift.small.f ≫ D₀.leviMap i) v ∈ D.M.integralPoints := by
  have h := IsConnectedReductive.of_fieldExtension (K := Ω) D₀.upper.pin.isConnectedReductive
  have := h.smooth
  have : IsAffine D₀.upper.group.X.left := isAffine_of_isAffineHom D₀.upper.group.X.hom
  have hn := (U₁.upper_nilpotent J hc).neg
  obtain ⟨v, hv⟩ := ((localExponential F D₀.upper.group h U₁.upper_bound).1 _ hn).1.exists
  refine ⟨v, ?_⟩
  obtain ⟨u, hu, he⟩ := U₁.initial_exponential J
  let X₁ := Lie.targetMapLinear N.small F J.toShift.shifted.basePoint
  let Y₁ := Lie.targetMapLinear N.small F (Lie.targetMapLinear D₀.shift.small.f F (-J.X₀))
  have hsum : X₁ + Y₁ = Lie.targetMapLinear N.small F J.Z₀ := by
    change Lie.targetMapLinear N.small F (Lie.targetMapLinear D₀.shift.small.f F J.X₀ + J.Z₀) + _ = _
    unfold Y₁
    rw [map_neg, map_neg, map_add, add_right_comm, add_neg_cancel, zero_add]
  have hfix : Lie.elementCentralizer N.point.D (X₁ + Y₁).toMul = ⊤ := by
    rw [hsum]
    obtain ⟨T⟩ := U₁.cv.exists_torusModel
    obtain ⟨red⟩ := T.exists_reduction coverReduction_proof
    obtain ⟨z, hz⟩ := (red.lie _).mpr hc
    rw [← hz]
    apply Lie.elementCentralizer_eq_top_of_mem_center_lie
    exact red.central _ z.toMul.val
  let Z₁ : CentralResidual N.point.D :=
    { X := X₁, Y := Y₁, u := u, v := rationalPoints.map N.small (rationalPoints.map D₀.shift.small.f v)
      first := ⟨N.shifted_nilpotent J, hu⟩
      second := ⟨(hn.map D₀.shift.small.f).map N.small, (hv.map D₀.shift.small.f).map N.small⟩
      fixed := hfix }
  have hm := N.models.model.map_incl_mem
    (Z₁.integral N.models.model.model N.models.model.reductive N.point.bound)
  change rationalPoints.map N.point.incl (u * rationalPoints.map N.small
    (rationalPoints.map D₀.shift.small.f v)) ∈ U₀.K at hm
  rw [map_mul, he, rationalPoints_map_map N.small, N.square, ← Category.assoc,
    ← rationalPoints_map_map _ f, rationalPoints_map_map D₀.shift.small.f, ← map_mul] at hm
  rw [← N.chart.model]
  apply (congrArg (fun K : Subgroup (rationalPoints D.G) =>
    (J.initialPoint i).val * rationalPoints.map (D₀.shift.small.f ≫ D₀.leviMap i) v ∈ K)
    M₀.levelM).mp
  exact hm

/-- Choose a rational correction in the covering Levi making the initial
    exponential integral in the original Levi. -/
def integralCorrection
    (hc : ∀ z : Space N.point.D, ⁅Lie.targetMapLinear N.small F J.Z₀, z⁆ = 0) :
    {v : rationalPoints D₀.upper.group // (J.initialPoint i).val *
      rationalPoints.map (D₀.shift.small.f ≫ D₀.leviMap i) v ∈ D.M.integralPoints} :=
  Classical.indefiniteDescription _ (U₁.exists_integral_residual J hc)

end CoverMap
end Attached
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
