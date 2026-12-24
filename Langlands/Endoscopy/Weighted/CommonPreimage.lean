import Langlands.Endoscopy.Weighted.CommonLift
import Langlands.Endoscopy.Weighted.LeviPreimageDescent
import Langlands.Endoscopy.Weighted.CentralizerCoverProof
import Langlands.Endoscopy.Weighted.DiagramMatchingConstruction
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof

/-! # Identifying the covering Levi at a common twist -/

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
variable {D₀} {i : D₀.Twists} (N : D₀.Attached M₀ E i)

/-- The inverse image in the derived cover identifies with the upper
face over the lower face, even when the ambient alignment is geometric. -/
theorem exists_coverMap (ht : N.Fits) {v₀ : DiagramPinned F Ω}
    {G₁ : GroupScheme (Spec (CommRingCat.of F))} {d₁ : G₁ ⟶ g.group}
    {π : v₀.group ⟶ G₁} (hc : IsSimplyConnectedDerivedCover d₁ π)
    {i₁ : n.group ⟶ g.group} {j₁ : p.group ⟶ v₀.group}
    (h₁ : LeviPreimage (π ≫ d₁) i₁ j₁ S.f)
    (ha : LeviPreimage.Aligned Ω i₁ N.large) : Nonempty N.CoverMap := by
  obtain ⟨F₁⟩ := N.exists_face
  obtain ⟨cv⟩ := centralizerCover M₀ N.point N.models.model (F₁.toLevi ht)
  have h₂ : LeviPreimage S.f D₀.shift.face.incl D₀.face.face.incl D₀.shift.small.f :=
    ⟨D₀.shift.face.centralizer.1, ⟨D₀.face.face.centralizer.1, D₀.shift.preimage⟩,
      D₀.shift.square⟩
  have h₃ : LeviPreimage (cv.πD ≫ cv.d) N.small cv.iR cv.πR := by
    refine ⟨F₁.centralizer.1, ?_, ?_⟩
    · rw [← F₁.comp]
      exact cv.representsR
    · rw [← F₁.comp]
      exact cv.leviMap.symm
  obtain ⟨e, he, _⟩ := (h₁.restrict h₂).compareGeometric h₃ hc cv.isCover
    (IsConnectedReductive.of_fieldExtension (K := Ω) D₀.upper.pin.isConnectedReductive)
    (ha.restrict D₀.shift.face.incl)
  exact ⟨F₁, ht, cv, e, he⟩

/-- Use the two standard faces and inverse image square of a matching
construction to supply the diagram side of the comparison. -/
theorem exists_coverMap_of_matching {v₀ : DiagramPinned F Ω}
    {J : DiagramJordan D gamma} {Q₁ : DiagramUnramified O J.ε} {A₁ : DiagramLeviPosition L v₀}
    (T : DiagramMatchingConstruction C M j J Q₁ U A₁) {i : T.twists.Twists}
    (N : T.twists.Attached M₀ E i) (ht : N.Fits)
    (ha : LeviPreimage.Aligned Ω T.lower.incl N.large) : Nonempty N.CoverMap := by
  obtain ⟨G₁, d₁, π, hc, he⟩ := A₁.cover.cover
  apply N.exists_coverMap ht hc (j₁ := T.upper.incl) _ ha
  rw [← he]
  exact ⟨T.lower.centralizer.1, ⟨T.upper.centralizer.1, T.preimage⟩, T.commutes⟩

/-- Choose the comparison for use in a family of twist presentations. -/
def coverMapOfMatching {v₀ : DiagramPinned F Ω}
    {J : DiagramJordan D gamma} {Q₁ : DiagramUnramified O J.ε} {A₁ : DiagramLeviPosition L v₀}
    (T : DiagramMatchingConstruction C M j J Q₁ U A₁) {i : T.twists.Twists}
    (N : T.twists.Attached M₀ E i) (ht : N.Fits)
    (ha : LeviPreimage.Aligned Ω T.lower.incl N.large) : N.CoverMap :=
  Classical.choice (exists_coverMap_of_matching T N ht ha)

end Attached
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
