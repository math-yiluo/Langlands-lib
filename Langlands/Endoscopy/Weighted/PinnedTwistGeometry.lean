import Langlands.Endoscopy.Weighted.PinnedAmbientIntegrals

/-! # A group presentation from the geometry at one twist -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s u l z a' b' i' j' k'

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace Unramified
open ActionOrbital CharZeroLocalField CentralizerArrangement.CoverCells.Heights
open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

open DiagramUnramifiedCharts GaloisPointComparison TwistedConjugacy
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace PinnedLevi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Q : InducedRegular.{a,b,d,0,w',0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : D.G ⟶ G} {V : TwistedUnit Q.R.space} {T : TwistedLeviModel B U m} {E : TwistChart U V}
  {n : ℕ} {J : Fin n → Type s} {q : Q.L.rows.regular}
  (I : PinnedLevi T E) (K : PinnedField T) (S : SurvivingClasses Q q J) (y : Fin n)

/-- Geometric coordinates at one semisimple part. The projection of the
stable locus lifts after a central translation. No orbit measures, weight
choices or alignment with an unramified endoscopic datum are required. -/
structure TwistGeometry where
  P : CentralizerPoint T ((I.originChart K).i.comp E.ambient.toMonoidHom) ((I.originChart K).x ∘ E.space)
  C : CentralizerModel P
  L : CentralizerLevi C
  Cv : CentralizerCover L
  torus : Cv.TorusModel
  X₀ : Cv.Representatives.{0,v,0,k}
  B₀ : Alignment X₀ (Q := Q) (J := J)
  levi : (B₀.R y).R ≃* rationalPoints L.R
  sc : (B₀.R y).S ≃* rationalPoints Cv.leviSc
  square : ∀ g, levi ((B₀.R y).π g) = rationalPoints.map Cv.πR (sc g)
  embed : (B₀.R y).V ↪ Space L.R
  equivariant : ∀ g v, embed (g • v) = levi g • embed v
  shift : Space L.R
  central : ∀ z : Space P.D, ⁅Lie.targetMapLinear (L.l ≫ L.p) F shift, z⁆ = 0
  lift : ∀ v ∈ (B₀.R y).C,
    Lie.targetMapLinear Cv.πR F (B₀.incl y ((B₀.R y).pr v)) + shift = embed v
  incl : ∀ g, E.ambient (rationalPoints.map P.incl (rationalPoints.map (L.l ≫ L.p) (levi g))) =
    (B₀.R y).incl g
  range : (B₀.R y).incl.range ≤ S.N y ∧
    S.N y ≤ (E.ambient.toMonoidHom.comp (rationalPoints.map P.incl)).range
  regular : ∀ x, RegularTorus (Lie.targetMapLieHom (L.l ≫ L.p) F (embed ((B₀.R y).X x)))
  unip : J y → rationalPoints G
  jordan : ∀ x, IsTwistedJordan (residueChar F) B ((I.originChart K).x ∘ E.space)
    (E.space.symm (S.ϕ ⟨y,x⟩)) P.point (unip x)
  log : ∀ x, IsSubgroupLog P.incl (unip x) (Lie.targetMapLieHom (L.l ≫ L.p) F (embed ((B₀.R y).X x)))

namespace TwistGeometry
variable {I K S y} (A : TwistGeometry.{v,w',k,a,b,d,s} I K S y)

def vector (x : J y) := Lie.targetMapLieHom (A.L.l ≫ A.L.p) F (A.embed ((A.B₀.R y).X x))

def small := (rationalPoints.map (A.L.l ≫ A.L.p)).comp A.levi.toMonoidHom

/-- Lift on the entire rational orbit using equivariance and the square
of differentials of the covering Levi. -/
theorem lifts (x : J y) : Lifts A.B₀ y x A.small (A.vector x) := by
  intro g z
  let v := g • (A.B₀.R y).X x
  have hv := A.lift v ((A.B₀.R y).stable g _ ((A.B₀.R y).reps.mem x))
  have he := congrArg (fun f => Lie.targetMapLinear f F (A.B₀.incl y ((A.B₀.R y).pr v))) A.Cv.leviMap
  simp only [Lie.targetMapLinear_comp A.Cv.πR (A.L.l ≫ A.L.p),
    Lie.targetMapLinear_comp A.Cv.iR (A.Cv.πD ≫ A.Cv.d), LinearMap.comp_apply] at he
  change ⁅rationalPoints.map (A.L.l ≫ A.L.p) (A.levi g) •
    Lie.targetMapLieHom (A.L.l ≫ A.L.p) F (A.embed ((A.B₀.R y).X x)) - _, z⁆ = 0
  rw [LeviDescentActual.smul_targetMapLieHom, ← A.equivariant]
  apply Eq.trans _ (A.central z)
  apply congrArg (fun t : Space A.P.D => ⁅t, z⁆)
  change Lie.targetMapLinear (A.L.l ≫ A.L.p) F (A.embed v) -
    Lie.targetMapLinear (A.Cv.πD ≫ A.Cv.d) F
      (Lie.targetMapLinear A.Cv.iR F (A.B₀.incl y ((A.B₀.R y).pr v))) = _
  rw [← hv, map_add, he, add_sub_cancel_left]

private theorem exists_chart (x : J y) : ∃ R : ClassChart A.B₀ y x,
    R.Y = A.vector x ∧ R.r = A.small ∧ CompactUnit R.orbit.dh :=
  ClassChart.exists_standard (A.vector x) (A.regular x) A.small (A.lifts x)

def chart (x : J y) := (A.exists_chart x).choose

theorem volume (x : J y) : CompactUnit (A.chart x).orbit.dh := (A.exists_chart x).choose_spec.2.2

def coordinates (x : J y) : (A.chart x).LeviCoordinates where
  levi := A.levi
  sc := A.sc
  map := A.square
  incl g := DFunLike.congr_fun (A.exists_chart x).choose_spec.2.1 g
  embed := A.embed
  equivariant := A.equivariant
  point := (A.exists_chart x).choose_spec.1

def point (x : J y) : JordanPointWithInclusions S E (A.chart x) where
  levi := A.coordinates x
  incl := MonoidHom.ext fun g => by
    rw [chart, (A.exists_chart x).choose_spec.2.1]
    exact A.incl g
  range := A.range
  δ := E.space.symm (S.ϕ ⟨y,x⟩)
  point := E.space.apply_symm_apply _
  unip := A.unip x
  jordan := A.jordan x
  log := by
    rw [chart, (A.exists_chart x).choose_spec.1]
    exact A.log x

variable (W : AmbientIntegrals T E) (hω : A.B₀.ω = W.ω)

include hω in
/-- Both character restrictions and the range of the Levi are fixed
before choosing the centralizer. -/
theorem level (x : J y) : TwistLevel (A.point x) where
  compact := I.compact
  origin := by
    obtain ⟨k, hk, he⟩ := E.origin
    rw [I.compact] at hk
    refine ⟨k⁻¹, Q.R.measure.K.inv_mem hk, ?_⟩
    change Q.R.space.left k⁻¹ Q.R.point = V.origin
    rw [← I.origin, ← he, ← Q.R.space.mul_left, inv_mul_cancel, Q.R.space.one_left]
  levi := by rw [I.range, MonoidHom.map_range]
  trivial t := by
    rw [hω]
    exact InducedRegular.trivial_connected W.ω W.character.restrict (S.label ⟨y,x⟩) t
  unit k hk := by rw [hω]; exact W.character.unit k hk
  cover z := by
    rw [hω]
    have h := W.character.on_cover A.Cv.isCover.isSimplyConnectedCover.isSimplyConnected
      ((A.Cv.πD ≫ A.Cv.d) ≫ A.P.incl) z
    simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using h

/-- Insert the factors compared at this twist into the original group
formula, keeping the normalization of the whole surviving family. -/
def presentation (factor : A.X₀.I → ℂ) (comparison : ∀ x (c : (A.B₀.R y).orbit x),
    ((A.B₀.ω (S.g ⟨y,x⟩) : ℂ) * (Q.sums q).factor (S.label ⟨y,x⟩)) *
      (A.B₀.ω ((A.B₀.R y).transporter x c) : ℂ) =
        (A.B₀.κ y : ℂ) * factor (A.B₀.index y ⟨x,c⟩)) : TwistPresentation S y where
  G := G
  M := D.G
  X := X
  B := B
  U := U
  m₀ := m
  T := T
  H := K.Overgroup
  i := (I.originChart K).i.comp E.ambient.toMonoidHom
  j := (I.originChart K).x ∘ E.space
  decomposition := (I.position K).2
  P := A.P
  C := A.C
  L := A.L
  Cv := A.Cv
  A := W.arrangement A.L
  D := A.torus
  Z := Classical.choice ((W.arrangement A.L).exists_coverCells A.torus)
  X₀ := A.X₀
  B₀ := A.B₀
  V := V
  E := E
  R := A.chart
  Y := A.point
  K := A.level W hω
  volume := A.volume
  evaluation x O hu := by
    refine TwistLevel.evaluation_of_original _ _ ?_ O hu
    rw [hω]
    exact W.atLevi A.L (S.label ⟨y,x⟩)
  factor := factor
  comparison := comparison

end TwistGeometry
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
