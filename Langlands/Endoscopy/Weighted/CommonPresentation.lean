import Langlands.Endoscopy.Weighted.CommonChart
import Langlands.Endoscopy.Weighted.TwistPresentation

/-! # Local descent data from the common diagram -/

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
namespace CoverMap
variable {N} (U₁ : N.CoverMap)
variable (ht : ∀ c, RegularTorus (Lie.targetMapLieHom U₁.cv.iR F (U₁.embed (J.point c))))
  (ω : P.R.G →* ℂˣ) (κ : D₀.Twists → ℂˣ)

attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2400000

/-- The compact subgroup in the source and the character restrictions
at one twist. -/
structure LevelData : Prop where
  compact : V.K = P.R.measure.K
  trivial : ∀ q (t : D₀.family.classes.original ⟨i,q⟩), ω t = 1
  unit : ∀ k ∈ V.K, ω k = 1
  cover : ∀ z, ω (N.ambient (rationalPoints.map (U₁.cv.πD ≫ U₁.cv.d) z)) = 1

variable (hgeo : DiagramGeometricExpStatement.{0})
  (T : ∀ q, U₁.StandardChart J ht ω κ q) (V₁ : U₁.LevelData ω)

include V₁ in
/-- The image of the integral Levi and the transported origin are
fixed by the ambient twist chart. -/
theorem level (q : D₀.Classes) : TwistLevel ((T q).jordan hgeo) where
  compact := V₁.compact
  origin := by
    obtain ⟨k, hk, hk'⟩ := E.origin
    rw [V₁.compact] at hk
    refine ⟨k⁻¹, P.R.measure.K.inv_mem hk, ?_⟩
    change P.R.space.left k⁻¹ P.R.point = V.origin
    rw [← N.chart.origin, ← hk', ← P.R.space.mul_left, inv_mul_cancel, P.R.space.one_left]
  levi := by rw [← B₀.levi.image, ← N.chart.group, MonoidHom.map_range]
  trivial := V₁.trivial q
  unit := V₁.unit
  cover := V₁.cover

/-- Assemble the local data for one surviving twist, using the very
same covering classes and projection at every twist. -/
def presentation (decomposition : HasExponentialDecomposition M₀
      (R.i.comp E.ambient.toMonoidHom) (R.x ∘ E.space))
    {A₁ : CentralizerArrangement.{0,w,m,e} (U₁.face.toLevi U₁.fits)}
    {D₁ : U₁.cv.TorusModel} (Z₁ : A₁.CoverCells D₁)
    (evaluation : ∀ q (O₁ : OrbitPair D₀.family.classes E (T q).chart), CompactUnit O₁.original.dh →
      (U₁.level J ht ω κ hgeo T V₁ q).Evaluation Z₁ O₁)
    (factor : J.Index → ℂ)
    (comparison : ∀ q (c : (J.refinement i).orbit q),
      ((ω (D₀.family.classes.g ⟨i,q⟩) : ℂ) *
        (P.sums j).factor (D₀.family.classes.label ⟨i,q⟩)) *
        (ω ((J.refinement i).transporter q c) : ℂ) = (κ i : ℂ) * factor ⟨q,c⟩) :
    TwistPresentation D₀.family.classes i where
  G := G
  M := D.G
  X := Y₀
  B := A₀
  U := U₀
  m₀ := f
  T := M₀
  H := H
  i := R.i.comp E.ambient.toMonoidHom
  j := R.x ∘ E.space
  decomposition := decomposition
  P := N.point
  C := N.models.model
  L := U₁.face.toLevi U₁.fits
  Cv := U₁.cv
  A := A₁
  D := D₁
  Z := Z₁
  X₀ := U₁.representatives J ht
  B₀ := U₁.alignment J ht ω κ
  V := V
  E := E
  R q := (T q).chart
  Y q := (T q).jordan hgeo
  K := U₁.level J ht ω κ hgeo T V₁
  volume q := (T q).unit
  evaluation := evaluation
  factor := factor
  comparison := comparison

end CoverMap
end Attached
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
