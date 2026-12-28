import Langlands.Endoscopy.Weighted.CommonLeviPlacement
import Langlands.Endoscopy.Weighted.LeviPinningReduction
import Langlands.Endoscopy.Weighted.LeviPinningWords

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
set_option maxHeartbeats 1600000

open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] twistedLeviTopology

open CentralizerArrangement.CoverCells.Heights
open scoped GroupScheme.Lie.FieldLie RationalLie
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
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
open Principal TorusAbelianization LocalDuality GeometricIntegralForms LatticeExponential

variable {J} {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  {C₁ : J.toShift.shifted.PinnedChart T₀} (P₀ : J.toShift.shifted.TorusPlacement (J.schemeInclusion i))

namespace CoverMap
variable {N} (U₁ : N.CoverMap)

variable {C₀ H₀ : GroupScheme (Spec (CommRingCat.of F))} {δ : H₀ ⟶ G} {π : C₀ ⟶ H₀}
  (h₀ : IsSimplyConnectedDerivedCover δ π)
  (b : C₁.LeviMatching (N.ambientPlacement P₀) h₀ (m := f) (t := P₀.t) rfl)


set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
variable {C₂ H₂ : GroupScheme (Spec (CommRingCat.of F))} {δ₂ : H₂ ⟶ D.G} {π₂ : C₂ ⟶ H₂}
  (h₂ : IsSimplyConnectedDerivedCover δ₂ π₂)

/-- Both ambient placements use exactly the torus of the original Levi. -/
def commonSquare (N : D₀.Attached M₀ E i) :
    LeviPinningSquare (P₀.choice h₂) ((N.ambientPlacement P₀).choice h₀) f where
  i := Iso.refl P₀.T
  agrees := (Category.id_comp (P₀.t ≫ f)).symm

/-- The two products for each pinning and the dual root groups are in
the coordinates of the chart on the full group. -/
structure PinningWords where
  coord : ∀ x, b.U.ad (push F Ω b.R.ad x) = b.ad (affinePointsTarget _ P₀.t 𝔸 x)
  twist : ∀ x, b.D.ad b.U.e (b.U.ad (push F Ω b.R.ad x)) =
    b.U.ad (push F Ω b.R.ad (push F Ω b.R.θ.hom x))
  conjugator : b.U.g ∈ (affinePointsTarget _ (LeviPinningSquare.intoPreimage
    (P₀.choice h₂) ((N.ambientPlacement P₀).choice h₀) f) 𝔸).range
  roots : b.Z.DualRootGroups (post F Ω (commonSquare P₀ h₀ h₂ N).torus)
  I₁ : Type
  groupWords : b.U.RankOneWords Ω I₁
  I₂ : Type
  lieWords : C₁.target.Z.splitting.RankOneWords Ω I₂

variable {P₀ h₀ b h₂} (w₀ : PinningWords P₀ h₀ b h₂)

include U₁ in
/-- The upper group is the preimage Levi of the centralizer cover at
this particular twist. -/
theorem derived_sc (a₀ : AlgebraicFundamentalGroup.Choice F D₀.upper.group) :
    IsSimplyConnected a₀.derived := by
  apply simplyConnected_of_preimage a₀ U₁.cv.isCover U₁.face.ψ _ U₁.cv.representsR U₁.e
  change (Dynamic.centralizer U₁.face.ψ).IsRepresentedBy (U₁.face.levi ≫ U₁.face.incl)
  rw [U₁.face.comp]
  exact U₁.face.centralizer

namespace PinningWords

local notation "R₀" => commonSquare P₀ h₀ h₂ N

def restriction :=
  let S₀ := Classical.choice M₀.nonempty_twistedSplitComponent
  (R₀).restriction (j := P₀.t) rfl
    (d := (𝟙 (N.ambientPlacement P₀).T - b.R.θ.hom) ≫ b.R.ad) b.ad b.U S₀.split S₀.centralizer
    M₀.isClosedSubgroup_hom (Category.id_comp P₀.t).symm b.hs w₀.conjugator w₀.groupWords

/-- Restriction to the Levi cover recovers a pinning whose extension
is the original one, including its splitting cochain. -/
def reduction (U₁ : N.CoverMap) : b.Reduction where
  a := P₀.choice h₂
  R := R₀
  ha := (Category.id_comp P₀.t).symm
  u := w₀.restriction.smaller
  hs := rfl
  hv := w₀.coord
  he := w₀.twist
  pin := w₀.restriction.extend _ rfl b.hs.symm
  roots := w₀.roots
  c := AlgebraicFundamentalGroup.chosenChoice F D₀.upper.group
    (IsConnectedReductive.of_fieldExtension (K := Ω) D₀.upper.pin.isConnectedReductive)
  sc := U₁.derived_sc _
  I := w₀.I₂
  words := w₀.lieWords

variable (r₀ : C₁.RootConditions)

def reduced := (w₀.reduction U₁).reduced (U₁.ambientLift h₀) (U₁.ambientLift_comp h₀)
  (j := J.schemeInclusion i) rfl M₀.isClosedSubgroup_hom r₀

def reducedGroupWords : (w₀.reduced U₁ r₀).t.RankOneWords Ω w₀.I₁ := by
  apply w₀.groupWords.restricted w₀.restriction
  let S₀ := Classical.choice M₀.nonempty_twistedSplitComponent
  have hd := LeviPinningSquare.derived_of_split (P₀.choice h₂)
    ((N.ambientPlacement P₀).choice h₀) S₀.split S₀.centralizer M₀.isClosedSubgroup_hom
  rw [commutator_def, Subgroup.commutator_le]
  intro x _ y _
  rw [commutatorElement_def]
  exact hd.containsCommutators _ x y

def reducedLieWords : (w₀.reduced U₁ r₀).p.RankOneWords Ω w₀.I₂ :=
  (w₀.reduction U₁).reducedWords (U₁.ambientLift h₀) (U₁.ambientLift_comp h₀)
    (j := J.schemeInclusion i) rfl M₀.isClosedSubgroup_hom r₀

theorem relative : ((U₁.fullTorus P₀ h₀ b).pinning r₀).relative = (w₀.reduced U₁ r₀).relative :=
  (w₀.reduction U₁).relative (U₁.ambientLift h₀) (U₁.ambientLift_comp h₀)
    (j := J.schemeInclusion i) rfl M₀.isClosedSubgroup_hom r₀

theorem normalized (ref : CoveringLevi.MatchedPinning.Reference F)
    (V₀ : (w₀.reduced U₁ r₀).Realization) (he : V₀.model.bundle = ref.realization.model.bundle) :
    ((U₁.fullTorus P₀ h₀ b).pinning r₀).relative = 1 :=
  (w₀.relative U₁ r₀).trans (ref.normalized V₀ he)

end PinningWords
end CoverMap
end Attached
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
