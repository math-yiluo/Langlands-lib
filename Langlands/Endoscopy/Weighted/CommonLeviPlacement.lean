import Langlands.Endoscopy.Weighted.CommonAmbientLift
import Langlands.Endoscopy.Weighted.CommonLeviProjection

/-! # Ambient placements for the preimage Levi comparison -/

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

/-- The lattice coordinates extend unchanged to the maximal torus of the full group. -/
def fullCoordinates (a : C₁.AmbientCoordinates P₀) :
    C₁.AmbientCoordinates (N.ambientPlacement P₀) where
  A := a.A
  l := a.l
  lift x := by
    rw [N.ambientPlacement_into P₀]
    exact a.lift x

namespace CoverMap
variable {N} (U₁ : N.CoverMap)

variable {C₀ H₀ : GroupScheme (Spec (CommRingCat.of F))} {δ : H₀ ⟶ G} {π : C₀ ⟶ H₀}
  (h₀ : IsSimplyConnectedDerivedCover δ π)
  (b : C₁.LeviMatching (N.ambientPlacement P₀) h₀ (m := f) (t := P₀.t) rfl)

/-- The square in the full group uses the lift of the fixed group's simply connected cover. -/
def fullTorus : J.FullTorus C₁ i where
  G := G
  m := f
  closed := M₀.isClosedSubgroup_hom
  placement := N.ambientPlacement P₀
  t := P₀.t
  ht := rfl
  cover := C₀
  derived := H₀
  δ := δ
  q := π
  sc := h₀
  f := U₁.ambientLift h₀
  square := U₁.ambientLift_comp h₀
  data := b

/-- A parameter for the given character of the full group and its restriction
    to the Levi suffice for comparison on the refined classes. -/
theorem fullTorus_agrees (ω : rationalPoints G →* ℂˣ)
    (hω : (TorusAbelianization.ambient (SeparableClosure F)
      ((N.ambientPlacement P₀).choice h₀)).HasParameter ω
      ((N.ambientPlacement P₀).ambientPairing b.c b.phase h₀ (regA := continuousDual) (identityMap _))
      (b.e.α, 1))
    (hm : P.L.ω.comp B₀.levi.equiv.toMonoidHom = ω.comp (rationalPoints.map f)) :
    (U₁.fullTorus P₀ h₀ b).Agrees := by
  have he := (hasParameter_iff (SeparableClosure F) ((N.ambientPlacement P₀).choice h₀)
    _ b.e.hy _).mp hω
  exact hm.trans (congrArg (fun χ => MonoidHom.comp χ (rationalPoints.map f)) he)

end CoverMap
end Attached
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
