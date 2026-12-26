import Langlands.Endoscopy.Weighted.CommonInitialSplit
import Langlands.Endoscopy.Weighted.DerivedCoverBound
import Langlands.Endoscopy.Weighted.CoverLieTransfer
import Langlands.Endoscopy.Weighted.CoverCharts
import Langlands.Endoscopy.Weighted.SemisimpleCharacterProof
import Langlands.Endoscopy.Weighted.DiagramMatchingBounds
import Langlands.Endoscopy.Weighted.CommonRegular

/-! # Exponential domain for the covering vector at a matched twist -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField GaloisPointComparison

/-- Negation preserves the common domain of topological nilpotence. -/
theorem IsTopNilpotent.neg {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    {X : Additive (lieKernel G K)} (hx : IsTopNilpotent G X) : IsTopNilpotent G (-X) := by
  intro n ρ
  have h := hx n ρ
  have h' := h.neg
  rw [neg_zero] at h'
  intro U hU
  change ∀ᶠ m : ℕ in atTop, (ρ.kernelDifferential K (-X)) ^ m ∈ U
  rw [map_neg]
  filter_upwards [h hU, h' hU] with m hm hm'
  rcases Nat.even_or_odd m with he | ho
  · rw [he.neg_pow]; exact hm
  · rw [ho.neg_pow]; exact hm'

/-- The rational exponential gives membership in every geometric graph domain. -/
theorem DiagramExponential.mem_of_topNilpotent {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (E : DiagramExponential G) (hG : IsConnectedReductive G) (hb : WaldspurgerGroupBound K G)
    {X : Additive (lieKernel G K)} (hx : IsTopNilpotent G X) :
    (GeometricLie.extend (SeparableClosure K) G X).val ∈ E.domain := by
  have := hG.smooth
  obtain ⟨g, hg⟩ := ((localExponential K G hG hb).1 X hx).1.exists
  exact ((E.graph _ _).mp (((diagramGeometricExp G inferInstance).2.2 hG hb).1 X g |>.mpr ⟨hx, hg⟩)).1

end Langlands.Endoscopy.Weighted

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6000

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
open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] twistedLeviTopology

open CentralizerArrangement.CoverCells.Heights
open scoped GroupScheme.Lie.FieldLie RationalLie
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
attribute [local instance] centralizerFinite
namespace CommonTwists
universe w
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y₀ : Type w} {A₀ : TwistedSpace (rationalPoints G) Y₀} {U₀ : TwistedUnit A₀}
  {f : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {M₀ : TwistedLeviModel A₀ U₀ f} {E : TwistChart U₀ V}
namespace Attached
variable {D₀} {i : D₀.Twists} (N : D₀.Attached M₀ E i) (J : D₀.Refined)

/-- The shifted initial vector in the neutral centralizer is topologically
    nilpotent by the exponential graph of the original integral row. -/
theorem shifted_nilpotent : IsTopNilpotent N.point.D
    (Lie.targetMapLinear N.small F J.toShift.shifted.basePoint) := by
  have := D.redG.smooth
  have : IsAffine D.G.X.left := isAffine_of_isAffineHom D.G.X.hom
  let x := Lie.targetMapLinear (J.schemeInclusion i) F J.toShift.shifted.basePoint
  have hx : IsTopNilpotent D.G x := by
    apply And.left (((diagramGeometricExp D.G inferInstance).2.2 D.redG (D.levi_bound M₀)).1 x
      (J.initialPoint i).val |>.mp ?_)
    exact (B₀.parameter.E.graph _ _).mpr ⟨J.initial_domain i, (J.initialPoint i).property.symm⟩
  apply (isTopNilpotent_iff_of_closed N.point.incl N.point.closed_incl _).mpr
  rw [← DiagramLeviCoverProof.targetMapLinear_comp, N.square, ← Category.assoc,
    DiagramLeviCoverProof.targetMapLinear_comp]
  exact hx.map f

namespace CoverMap
variable {N} (U₁ : N.CoverMap)

/-- The covering Levi is closed in the simply connected cover. -/
theorem closed_upper : IsClosedSubgroup (U₁.e.hom ≫ U₁.cv.iR) := by
  have h := IsConnectedReductive.of_fieldExtension (K := Ω) D₀.upper.pin.isConnectedReductive
  have := h.smooth
  have := h.connectedSpace
  have := U₁.cv.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.smooth
  have := U₁.cv.representsR.1
  have : Mono (U₁.e.hom ≫ U₁.cv.iR).hom.hom := by
    rw [Grp.comp_hom_hom]
    infer_instance
  exact HomImage.isClosedSubgroup_of_mono _

include U₁ in
theorem upper_bound : WaldspurgerGroupBound F D₀.upper.group := by
  have := U₁.cv.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.smooth
  exact (N.point.bound.of_derivedCover U₁.cv.isCover).of_closedSubgroup U₁.closed_upper

variable (hc : ∀ z : Space N.point.D, ⁅Lie.targetMapLinear N.small F J.Z₀, z⁆ = 0)

include U₁ hc in
/-- The difference on the centralizer side is exactly the central shift.
    Transfer the spectral estimate to the derived cover before restricting. -/
theorem upper_nilpotent : IsTopNilpotent D₀.upper.group J.X₀ := by
  have := U₁.cv.isCover.isConnectedReductive.smooth
  apply (isTopNilpotent_iff_of_closed _ U₁.closed_upper _).mpr
  refine (CoverDifferential.exists_exponential
    U₁.cv.isCover.isSimplyConnectedCover.isSimplyConnected N.point.bound _
    (DiagramLieCoverLie.targetMapLinear_injective U₁.cv.isCover) ?_ (N.shifted_nilpotent J)).1
  intro z
  rw [← DiagramLeviCoverProof.targetMapLinear_comp, Category.assoc, U₁.comp,
    DiagramLeviCoverProof.targetMapLinear_comp, ← map_sub]
  change ⁅Lie.targetMapLinear N.small F (Lie.targetMapLinear D₀.shift.small.f F J.X₀ + J.Z₀ -
    Lie.targetMapLinear D₀.shift.small.f F J.X₀), z⁆ = 0
  rw [add_sub_cancel_left]
  exact hc z

/-- Construct the initial splitting from the attached cover and centrality. -/
def initialSplitOfCover : J.InitialSplit i := by
  let E₀ := Classical.choice (diagramGeometricExp D₀.upper.group inferInstance).1
  apply J.initialSplit i E₀
  have h := IsConnectedReductive.of_fieldExtension (K := Ω) D₀.upper.pin.isConnectedReductive
  have hm := E₀.mem_of_topNilpotent h U₁.upper_bound (U₁.upper_nilpotent J hc).neg
  change lieKernelMapLinear D₀.upper.group (Algebra.ofId F Ω) (-J.X₀) ∈ E₀.domain at hm
  rw [map_neg] at hm
  exact hm

end CoverMap
end Attached

section Matching
variable {v₀ : DiagramPinned F (SeparableClosure F)}
    {J : DiagramJordan D gamma} {Q₁ : DiagramUnramified O J.ε} {A₁ : DiagramLeviPosition L v₀}
    (T : DiagramMatchingConstruction C M j J Q₁ U A₁)
    {i : T.twists.Twists} (N : T.twists.Attached M₀ E i)
    (a₁ : LeviPreimage.Aligned (SeparableClosure F) T.lower.incl N.large) (R₁ : T.twists.Refined)

/-- For an aligned matching construction the toral calculation proves the
    centrality needed for the splitting. -/
def alignedSplit (U₂ : N.CoverMap) : R₁.InitialSplit i :=
  U₂.initialSplitOfCover R₁ (shift_central T N a₁ R₁)

end Matching
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
