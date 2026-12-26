import Langlands.Endoscopy.Weighted.AlignedToral
import Langlands.Endoscopy.Weighted.CommonAmbientVectors
import Langlands.Endoscopy.Weighted.CommonCoverFamily
import Langlands.Endoscopy.Weighted.CommonChart

/-! # Regularity of the common classes at every twist -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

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

section Lift
variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {G G' D D' H H' P R : GroupScheme (Spec (CommRingCat.of k))}
  {d : D ⟶ G} {d' : D' ⟶ G'} {π : H ⟶ D} {π' : H' ⟶ D'}
  {i : R ⟶ G} {i' : R ⟶ G'} {j : P ⟶ H} {j' : P ⟶ H'} {f : P ⟶ R}

local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap k K)

/-- A geometric comparison downstairs also aligns any two lifts of the
same map from a connected reductive source to the derived covers. -/
theorem aligned_derived_cover (a : LeviPreimage.Aligned K i i')
    (c : IsSimplyConnectedDerivedCover d π) (c' : IsSimplyConnectedDerivedCover d' π')
    (hP : IsConnectedReductive P) (hj : j ≫ π ≫ d = f ≫ i) (hj' : j' ≫ π' ≫ d' = f ≫ i') :
    LeviPreimage.Aligned K j j' := by
  obtain ⟨e, he⟩ := a
  have cK' := c'.fieldBaseChange K
  obtain ⟨u, hu⟩ := LeviPreimage.lift (c.fieldBaseChange K) cK' e
  refine ⟨u, ?_⟩
  apply cK'.isSimplyConnectedCover.isCentralIsogeny.cancel_of_connectedReductive
    (connectedReductiveFieldExtensionStatement k K P hP)
  apply cK'.isDerivedSubgroup.isRepresentedBy.hom_ext
  simp only [Category.assoc, hu]
  have hjK := congrArg (𝔹).map hj
  have hjK' := congrArg (𝔹).map hj'
  simp only [Functor.map_comp] at hjK hjK'
  rw [hjK', ← Category.assoc ((𝔹).map π), ← Category.assoc, hjK, Category.assoc, he]

end Lift

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular} {s c h b₀ g : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] twistedLeviTopology

open CentralizerArrangement.CoverCells.Heights
open scoped GroupScheme.Lie.FieldLie RationalLie
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
attribute [local instance] centralizerFinite

namespace CommonTwists
universe w
variable
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y₀ : Type w} {A₀ : TwistedSpace (rationalPoints G) Y₀} {U₀ : TwistedUnit A₀}
  {f : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {M₀ : TwistedLeviModel A₀ U₀ f} {E : TwistChart U₀ V}
variable {v₀ : DiagramPinned F (SeparableClosure F)}
    {J : DiagramJordan D gamma} {Q₁ : DiagramUnramified O J.ε} {A₁ : DiagramLeviPosition L v₀}
    (T : DiagramMatchingConstruction C M j J Q₁ U A₁)
    {i : T.twists.Twists} (N : T.twists.Attached M₀ E i)
    (a₁ : LeviPreimage.Aligned (SeparableClosure F) T.lower.incl N.large) (R₁ : T.twists.Refined)

include a₁ R₁ in
theorem vector_regular (q : T.twists.Classes) : RegularTorus (N.vector q) :=
  (a₁.restrict T.twists.shift.face.incl).regular_of_toral (g := g) R₁.regular
    (ambient_class T R₁ q)

include a₁ in
theorem shift_central (z : Space N.point.D) : ⁅Lie.targetMapLinear N.small F R₁.Z₀, z⁆ = 0 := by
  have h : IsDiagramCentralLie g.pin R₁.w (Lie.targetMapLinear (ambientInclusion T) F R₁.Z₀) := by
    rw [ambient_center T R₁]
    exact R₁.central
  exact (a₁.restrict T.twists.shift.face.incl).central_of_toral (g := g) h z

variable (U₂ : N.CoverMap)

include a₁ in
theorem aligned_cover : LeviPreimage.Aligned Ω (ambientCoverInclusion T) (U₂.e.hom ≫ U₂.cv.iR) := by
  obtain ⟨G₁, d₁, π, hc, he⟩ := A₁.cover.cover
  apply aligned_derived_cover (a₁.restrict T.twists.shift.face.incl) hc U₂.cv.isCover
    (IsConnectedReductive.of_fieldExtension (K := Ω) T.twists.upper.pin.isConnectedReductive)
    (f := T.twists.shift.small.f)
  · rw [ambientCoverInclusion, Category.assoc, ← he, T.commutes, ← Category.assoc,
      T.twists.shift.square, Category.assoc]
  · rw [Category.assoc, U₂.comp]
    rfl

include a₁ in
theorem cover_regular (k : R₁.Index) :
    RegularTorus (Lie.targetMapLieHom U₂.cv.iR F (U₂.embed (R₁.point k))) := by
  have h := (aligned_cover T N a₁ U₂).regular_of_toral (g := v₀)
    (ambientCoverPoint_regular T R₁) (ambient_cover_class T R₁ k)
  rw [Lie.targetMapLinear_comp, LinearMap.comp_apply] at h
  exact h

/-- The regularity and central shift calculations supply the standard
measure chart for each ordinary class of this twist. -/
def standardChart (ω : P.R.G →* ℂˣ) (κ : T.twists.Twists → ℂˣ) (q : T.twists.Classes) :
    U₂.StandardChart R₁ (cover_regular T N a₁ R₁ U₂) ω κ q :=
  Classical.choice (U₂.exists_chart R₁ (cover_regular T N a₁ R₁ U₂) ω κ
    (shift_central T N a₁ R₁) q (vector_regular T N a₁ R₁ q))

end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
