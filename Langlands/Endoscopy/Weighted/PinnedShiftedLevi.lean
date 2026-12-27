import Langlands.Endoscopy.Weighted.PinnedTwistGeometry
import Langlands.Endoscopy.Weighted.ShiftedTwistAction

/-! # A shifted Levi at a single twist -/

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
  {n : ℕ} {J : Type s} [Finite J] {q : Q.L.rows.regular}
  (I : PinnedLevi T E) (K : PinnedField T) (S : SurvivingClasses Q q (fun _ : Fin n => J)) (y : Fin n)

open Nonstandard GeometricLie StableOrbit LocalDuality

/-- A shifted stable locus and its refinement at the specified twist.
The ordinary class index type is fixed across twists. The groups,
representatives and projection used here are local to `y`. -/
structure ShiftedLevi where
  P : CentralizerPoint T ((I.originChart K).i.comp E.ambient.toMonoidHom) ((I.originChart K).x ∘ E.space)
  C : CentralizerModel P
  L : CentralizerLevi C
  Cv : CentralizerCover L
  torus : Cv.TorusModel
  M : DiagramPinned F (SeparableClosure F)
  N : DiagramPinned F (SeparableClosure F)
  [affM : IsAffine M.group.X.left]
  [affN : IsAffine N.group.X.left]
  Y : Space M.group
  shift : ShiftedClass M Y
  V₁ : LiePinnedCover M N
  H₁ : LocalFieldIntegralModel F N.group
  action : PinnedCoverAction torus V₁ H₁
  low : shift.n.group ≅ L.R
  square : action.e.hom ≫ Cv.πR = shift.D.f ≫ low.hom
  R : SCRefinement.{a,0,s} Q.R.G J
  levi : R.incl.range ≤ Q.M
  lower : R.R ≃* rationalPoints shift.n.group
  upper : R.S ≃* rationalPoints M.group
  map : ∀ g, lower (R.π g) = shift.π (upper g)
  coord : R.V ↪ Space shift.n.group
  read : R.W ↪ Space M.group
  equivariant : ∀ g v, coord (g • v) = lower g • coord v
  equivariantSC : ∀ g v, read (R.π g • v) = upper g • read v
  presentation : shift.Presentation R read
  projection : ∀ v ∈ R.C, shift.D.shift shift.Z (read (R.pr v)) = coord v
  central : ∀ z : Space P.D,
    ⁅Lie.targetMapLinear (L.l ≫ L.p) F (Lie.targetMapLinear low.hom F shift.Z), z⁆ = 0
  incl : ∀ g, E.ambient (rationalPoints.map P.incl (rationalPoints.map (L.l ≫ L.p)
    (rationalPoints.map low.hom (lower g)))) = R.incl g
  range : R.incl.range ≤ S.N y ∧ S.N y ≤ (E.ambient.toMonoidHom.comp (rationalPoints.map P.incl)).range
  regular : ∀ x, RegularTorus (Lie.targetMapLieHom (L.l ≫ L.p) F
    (Lie.targetMapLieHom low.hom F (coord (R.X x))))
  cover_regular : ∀ c, RegularTorus (Lie.targetMapLieHom Cv.iR F
    (action.embed (read (scOrbitPoint R.π R.pr R.X c))))
  unip : J → rationalPoints G
  jordan : ∀ x, IsTwistedJordan (residueChar F) B ((I.originChart K).x ∘ E.space)
    (E.space.symm (S.ϕ ⟨y,x⟩)) P.point (unip x)
  log : ∀ x, IsSubgroupLog P.incl (unip x) (Lie.targetMapLieHom (L.l ≫ L.p) F
    (Lie.targetMapLieHom low.hom F (coord (R.X x))))

namespace ShiftedLevi
attribute [instance] affM affN
variable {I K S y} (A : ShiftedLevi I K S y)

abbrev Index := Σ x, A.R.orbit x

def point (c : A.Index) := A.read (scOrbitPoint A.R.π A.R.pr A.R.X c)

/-- The covering points used by the integrals are read off the refined
ordinary orbit representatives, retaining the transporter indices. -/
def representatives : A.Cv.Representatives where
  I := A.Index
  finite := inferInstanceAs (Finite (Σ x, A.R.orbit x))
  point c := A.action.embed (A.point c)
  toral c := ⟨⟨_, rfl⟩, (A.cover_regular c).2⟩
  regular c := (A.cover_regular c).1

variable (ω : Q.R.G →* ℂˣ) (κ : ℂˣ)

/-- Extend the one refinement constantly for the local integral
calculation. Only the component at `y` is compared to the group labels. -/
def alignment : Alignment A.representatives (Q := Q) (J := fun _ : Fin n => J) where
  ω := ω
  R _ := A.R
  levi _ := A.levi
  index _ := Equiv.refl _
  incl _ := A.read.trans A.action.embed
  point _ _ := rfl
  κ _ := κ

omit [Finite J] in
/-- Differentiating the square carries the shift to the translation in
the actual Levi of the centralizer. -/
theorem lift (v : A.R.V) (hv : v ∈ A.R.C) :
    Lie.targetMapLinear A.Cv.πR F (A.action.embed (A.read (A.R.pr v))) +
      Lie.targetMapLinear A.low.hom F A.shift.Z = Lie.targetMapLinear A.low.hom F (A.coord v) := by
  have he := congrArg (fun f => Lie.targetMapLinear f F (A.read (A.R.pr v))) A.square
  simp only [Lie.targetMapLinear_comp, LinearMap.comp_apply] at he
  change Lie.targetMapLinear A.Cv.πR F (Lie.targetMapLinear A.action.e.hom F (A.read (A.R.pr v))) + _ = _
  rw [he, ← map_add]
  exact congrArg (Lie.targetMapLinear A.low.hom F) (A.projection v hv)

/-- Construct the single-twist geometry from the shifted Levi and the
square of the two covering maps. -/
def geometry : TwistGeometry I K S y where
  P := A.P
  C := A.C
  L := A.L
  Cv := A.Cv
  torus := A.torus
  X₀ := A.representatives
  B₀ := A.alignment ω κ
  levi := A.lower.trans (rationalPoints.mapEquiv A.low)
  sc := A.upper.trans (rationalPoints.mapEquiv A.action.e)
  square g := by
    change rationalPoints.map A.low.hom (A.lower (A.R.π g)) =
      rationalPoints.map A.Cv.πR (rationalPoints.map A.action.e.hom (A.upper g))
    rw [A.map]
    have h := congrArg (fun f => rationalPoints.map f (A.upper g)) A.square.symm
    simpa only [ShiftedClass.π, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using h
  embed := A.coord.trans (Lie.targetEquiv A.low F).toEmbedding
  equivariant g v := by
    change Lie.targetMapLieHom A.low.hom F (A.coord (g • v)) =
      rationalPoints.map A.low.hom (A.lower g) • Lie.targetMapLieHom A.low.hom F (A.coord v)
    rw [LeviDescentActual.smul_targetMapLieHom, A.equivariant]
  shift := Lie.targetMapLinear A.low.hom F A.shift.Z
  central := A.central
  lift := A.lift
  incl := A.incl
  range := A.range
  regular := A.regular
  unip := A.unip
  jordan := A.jordan
  log := A.log

end ShiftedLevi
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
