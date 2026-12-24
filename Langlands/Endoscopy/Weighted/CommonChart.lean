import Langlands.Endoscopy.Weighted.CommonLift

/-! # Standard class charts in the ambient centralizer of a twist -/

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

/-- Standard measure and prescribed image of the chosen ordinary class. -/
structure StandardChart (q : D₀.Classes) where
  chart : ClassChart (U₁.alignment J ht ω κ) i q
  vector : chart.Y = N.vector q
  map : chart.r = rationalPoints.map N.small
  unit : CompactUnit chart.orbit.dh

theorem exists_chart (hc : ∀ z : Space N.point.D, ⁅Lie.targetMapLinear N.small F J.Z₀, z⁆ = 0)
    (q : D₀.Classes) (hy : RegularTorus (N.vector q)) :
    Nonempty (U₁.StandardChart J ht ω κ q) := by
  obtain ⟨T, hY, hr, hm⟩ := ClassChart.exists_standard _ hy _ (U₁.lifts J ht ω κ hc q)
  exact ⟨T, hY, hr, hm⟩

namespace StandardChart
variable {J U₁ ht ω κ} {q : D₀.Classes} (T : U₁.StandardChart J ht ω κ q)

/-- The Levi downstairs is the one used for the common classes. The
identification upstairs is the isomorphism in the cover square. -/
def coordinates : T.chart.LeviCoordinates where
  levi := MulEquiv.refl _
  sc := rationalPoints.mapEquiv U₁.e
  map z := by
    change rationalPoints.map D₀.shift.small.f z =
      rationalPoints.map U₁.cv.πR (rationalPoints.map U₁.e.hom z)
    rw [← U₁.square]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  incl z := by
    change T.chart.r z = rationalPoints.map (U₁.face.levi ≫ U₁.face.incl) z
    rw [T.map, U₁.face.comp]
    rfl
  embed := Function.Embedding.refl _
  equivariant _ _ := rfl
  point := by
    change T.chart.Y = Lie.targetMapLieHom (U₁.face.levi ≫ U₁.face.incl) F (D₀.representative q)
    rw [U₁.face.comp]
    exact T.vector

/-- Both subgroup inclusions are retained at the matched Jordan point. -/
def jordan (hgeo : DiagramGeometricExpStatement.{0}) :
    JordanPointWithInclusions D₀.family.classes E T.chart where
  levi := T.coordinates
  incl := by rw [T.map]; exact N.small_factor
  range := N.inclusions J
  δ := N.delta q
  point := E.space.apply_symm_apply _
  unip := N.unip q
  jordan := N.jordan q
  log := by rw [T.vector]; exact N.subgroup_log hgeo q

end StandardChart
end CoverMap
end Attached
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
