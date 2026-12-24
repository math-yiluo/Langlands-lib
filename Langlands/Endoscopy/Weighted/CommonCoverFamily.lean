import Langlands.Endoscopy.Weighted.CommonConjugation
import Langlands.Endoscopy.Weighted.CommonPreimage
import Langlands.Endoscopy.Weighted.OriginalAlignment
import Langlands.Endoscopy.Weighted.DiagramOriginalMatching
import Langlands.Endoscopy.Weighted.CommonAlignment

/-! # Common covering maps in integral position -/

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

/-- Integral models and the maps to their individual centralizer covers,
indexed by one common family of twists. -/
structure Covers (M₀ : TwistedLeviModel A₀ U₀ f) (E : TwistChart U₀ V) where
  attached : ∀ i, D₀.Attached M₀ E i
  cover : ∀ i, (attached i).CoverMap

variable {P₀ : CentralizerPoint M₀ (R.i.comp E.ambient.toMonoidHom) (R.x ∘ E.space)}
  {v₀ : DiagramPinned F (SeparableClosure F)}

/-- Compose the two geometric alignments over the same rational Levi,
then descend the comparison on the covering Levis separately for each twist. -/
theorem exists_covers {J : DiagramJordan D gamma} {Q₁ : DiagramUnramified O J.ε}
    {A₁ : DiagramLeviPosition L v₀} (T : DiagramMatchingConstruction C M j J Q₁ U A₁)
    (hc : AmbientTwist T.matching.levi M₀ E) (pos : IntegralPosition T.alignment)
    (hp : B.left (twistRationalMap F D.G P₀.x) Q₁.point.twist.origin = Q₁.point.twist.base)
    {V₁ : DiagramOriginalDirection Q₁ P₀} (A₂ : V₁.CentralizerData L U)
    (H₁ : DiagramOriginalBorel M₀ U) (F₁ : A₂.OriginalFace T.lower) :
    Nonempty (T.twists.Covers M₀ E) := by
  choose N ht using T.twists.exists_positioned hc pos
  refine ⟨N, fun i => Attached.coverMapOfMatching T (N i) (ht i) ?_⟩
  have hal : LeviPreimage.Aligned Ω T.lower.incl (T.alignment.right.hom ≫ V₁.i) :=
    (A₂.restriction H₁).aligned T F₁.iso F₁.square
  obtain ⟨e₁, he₁⟩ := hal
  obtain ⟨e₂, he₂⟩ := (N i).aligned_large V₁ hp
  exact ⟨e₁ ≪≫ e₂, by rw [Iso.trans_hom, ← Category.assoc, he₁, he₂]⟩

/-- Choose the lower parabolic from the original direction and realign
integrally before forming the family. The original face comparison applies
to the new realization at the same position. -/
theorem exists_matching_covers [IsTopologicalGroup H] [T2Space H]
    (construction : DiagramMatchingConstructionStatement.{a,b,d,e,m,v})
    (coordinates : DiagramUnramifiedCoordinatesStatement.{v})
    (hc : DiagramMatchingClassesStatement.{a,b,d,e,m,v}) (hg : DiagramGeometricClassStatement.{0,v})
    (hk : DiagramCommonClassesStatement.{v})
    (hw : WaldspurgerGroupBound F D.G) (hu : Nonempty (AmbientUnitPosition P R.i R.x))
    (hm : DiagramRowModel C M j) (hp : D.HasPinning) (hd : HasFixedRegularDirection D.t D.α)
    (T : RegularDiagramFibre O (C.target (P.L.q j.val)))
    {J : DiagramJordan D (C.target (P.L.q j.val))} (I : IntegralRepresentative O J)
    {Q₁ : DiagramUnramified O I.J.ε}
    (hbase : B.left (twistRationalMap F D.G P₀.x) Q₁.point.twist.origin = Q₁.point.twist.base)
    {V₁ : DiagramOriginalDirection Q₁ P₀} (A₂ : V₁.CentralizerData L U)
    (H₁ : DiagramOriginalBorel M₀ U) (q : DiagramParabolicLift L v₀)
    (hw' : v₀.RationalChamber) (hg' : g.RationalChamber) (hs : IsQuasiSplit s.group)
    (hb : IsQuasiSplit b₀.group) (ht : U.θ = L.T.θ) (hπ : U.projection = L.T.π)
    (hr : DiagramReferenceRegular L U Q₁.coordinate.ν (C.target (P.L.q j.val)))
    (ha : ∀ (d : DiagramLeviPosition L v₀) (N : DiagramMatchingConstruction C M j I.J Q₁ U d),
      AmbientTwist N.matching.levi M₀ E) :
    ∃ (d : DiagramLeviPosition L v₀) (N : DiagramMatchingConstruction C M j I.J Q₁ U d),
      d.π = q.π ∧ d.e = q.e ∧ d.index = q.index ∧ Nonempty (N.twists.Covers M₀ E) := by
  obtain ⟨d, ⟨N⟩, heπ, he, hi, faces⟩ := A₂.matching construction coordinates hw hu hm hp hd T I
    H₁ q hw' hg' hs hb ht hπ hr
  obtain ⟨N', ⟨pos⟩⟩ := exists_positioned_matching hc hg hk hw hu hm hp hd T I hb N
  obtain ⟨F₁⟩ := faces N'.n N'.lower
  exact ⟨d, N', heπ, he, hi, exists_covers N' (ha d N') pos hbase A₂ H₁ F₁⟩

end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
