import Langlands.Endoscopy.Weighted.CoverPair
import Langlands.Endoscopy.Weighted.TwistDescent

/-! # The integral expansion for the classes at one twist -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {X₀ : Cv.Representatives.{u,v,w,k}} {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,u,w',u} F} {B₀ : Alignment X₀ (Q := Q) (J := J)}
  {q : Q.L.rows.regular} {S : SurvivingClasses Q q J} {y : Fin n} {x : J y}

open CharZeroLocalField
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel

variable {V : TwistedUnit Q.R.space} {E : TwistChart U V} {R : ClassChart B₀ y x}

variable {A : CentralizerArrangement.{u,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}
  {W : Z.Heights} {m : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))}

namespace ClassChart
variable (R₀ : ∀ x, ClassChart B₀ y x)

/-- The normalization relation restricted to the classes of this twist. -/
def NormalizedAt (m : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))) : Prop :=
  ∀ x c, NormalizedHaar.{u,u,u,u,u,u} (rationalPoints.map (Cv.πD ≫ Cv.d))
    (stabilizer (rationalPoints P.D) (R₀ x).Y)
    (stabilizer (rationalPoints Cv.cover) (X₀.image (label B₀ y x c)))
    ((R₀ x).atRep c).a (R₀ x).orbit.ν (m (label B₀ y x c)).ν

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- A single twist already indexes the covering classes bijectively, so
agreement of conjugated volumes follows from injectivity of that index. -/
theorem choose_at (hp : CoverLieProjectionStatement.{u}) (hr : CoverReductionStatement.{u})
    (ht : CoverTorusMeasuresStatement.{u}) (W : Z.Heights) :
    ∃ m : ∀ c, OrbitMeasure (groupHaar D.S) (stabilizer (rationalPoints Cv.cover) (X₀.image c)),
      NormalizedAt R₀ m ∧ Nonempty (W.Measures X₀ m) := by
  let B₁ : Alignment X₀ (Q := Q) (J := fun _ : Fin 1 => J y) :=
    { ω := B₀.ω
      R := fun _ => B₀.R y
      levi := fun _ => B₀.levi y
      index := fun _ => B₀.index y
      incl := fun _ => B₀.incl y
      point := fun _ => B₀.point y
      κ := fun _ => B₀.κ y }
  let R₁ : ∀ z x, ClassChart B₁ z x := fun _ x =>
    ⟨(R₀ x).Y, (R₀ x).regular, (R₀ x).orbit, (R₀ x).r, (R₀ x).lifts⟩
  have hag : Agrees R₁ := by
    intro z x c z' x' c' he
    have hz : z = z' := Subsingleton.elim _ _
    subst z'
    have hh : (⟨x, c⟩ : Σ x, (B₁.R z).orbit x) = ⟨x', c'⟩ := (B₁.index z).injective he
    cases hh
    rfl
  obtain ⟨m, hm⟩ := choose_measures R₁ hp hr ht D one_pos hag
  exact ⟨m, hm 0, W.exists_measures X₀ m⟩

end ClassChart

/-- Compatibility of the original twisted unit, Levi and character with a
change of coordinates at a Jordan point. -/
structure TwistLevel (Y : JordanPointWithInclusions S E R) : Prop where
  compact : V.K = Q.R.measure.K
  origin : V.origin ∈ Q.R.coset
  levi : Q.M = (rationalPoints.map m₀).range.map E.ambient.toMonoidHom
  trivial : ∀ t : S.original ⟨y,x⟩, B₀.ω t = 1
  unit : ∀ k ∈ V.K, B₀.ω k = 1
  cover : ∀ z, B₀.ω (E.ambient (rationalPoints.map P.incl (rationalPoints.map (Cv.πD ≫ Cv.d) z))) = 1

namespace TwistLevel

variable [IsAffineHom M.X.hom] {Y : JordanPointWithInclusions S E R} (K : TwistLevel Y)

open Level (restrict right)

include K in
theorem left (Z : A.CoverCells D) (a : Q.R.G) (ha : a ∈ Q.M) (g : Q.R.G) :
    Level.weight Z E (a * g) = Level.weight Z E g := by
  rw [K.levi, ← Z.actual.2.2.1] at ha
  obtain ⟨_, ⟨t,rfl⟩,rfl⟩ := ha
  have hp := (centralizerPositivityStatement T P C L A (unitOfModel C.model) Z.CH Z.actual).1
  have hw := fun g => Z.CH.twisted.centered_weight A.rootSet' A.leviSpace' g (hp g)
  change Level.weight Z E (E.ambient (Z.CH.twisted.embedM t) * g) = _
  rw [Level.weight, Level.weight, map_mul, E.ambient.symm_apply_apply, ← hw, ← hw, Z.CH.twisted.centered_left]

/-- The integrand at the original representative, using the transported
Iwasawa heights. It is independent of the measures and the transfer factors. -/
def integrand (K : TwistLevel Y) (Z : A.CoverCells D) (f : Q.R.X → ℂ) :=
  twistedIntegrand Q.R.space ((Q.sums q).δ (S.label ⟨y,x⟩)) (S.original ⟨y,x⟩)
    ((Q.sums q).le_full _) B₀.ω K.trivial f (Level.weight Z E)
    (fun t => K.left Z _ (ClassDescent.UnitData.original_mem t))

/-- Representation of the original distribution on compactly supported,
locally constant tests in the group measures of an orbit pair. -/
def Evaluation (K : TwistLevel Y) (Z : A.CoverCells D) (O : OrbitPair S E R) : Prop :=
  letI := Q.top.topX
  ∀ f : Q.R.X → ℂ, IsLocallyConstant f → HasCompactSupport f →
    Integrable (K.integrand Z f) O.original.ν ∧
    Q.R.J Q.R.measure.μ f (Q.A.eval (Q.index q (S.label ⟨y,x⟩))) =
      (twistedDiscriminantFactor F Y.action : ℂ) * ∫ p, K.integrand Z f p ∂O.original.ν

set_option maxHeartbeats 800000 in
/-- The original integral in the format for restriction to a connected centralizer. -/
def unitData (K : TwistLevel Y) (O : OrbitPair S E R) (N : W.Measures X₀ m)
    (δ : A.faceIndices → X₀.I → ℂ) : (N.descent S δ B₀).UnitData ⟨y,x⟩ := by
  have : Smooth G.X.hom := T.isConnectedReductive_ambient.smooth
  exact {
    U := V
    hK := K.compact
    origin := K.origin
    L := Space G
    dim := Lie.finite_lieKernel_of_smooth G
    σ := Y.action
    E := A.E
    Φ := A.R'
    a := A.Rr'.subtorusSpace A.V'.f
    height := fun g => Z.CH.twisted.height (E.ambient.symm g)
    left := K.left Z
    right := right Z E
    trivial := K.trivial
    unit := K.unit
    original := O.original
    moved := O.moved
    transport := O.transport }

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
/-- A class point from the original presentation and a normalized covering measure. -/
def classPoint (K : TwistLevel Y) (O : OrbitPair S E R) (N : W.Measures X₀ m)
    (δ : A.faceIndices → X₀.I → ℂ) (h : HasExponentialDecomposition T i j)
    (ev : K.Evaluation Z O)
    (hn : ∀ c : (B₀.R y).orbit x,
      NormalizedHaar.{u,u,u,u,u,u} (rationalPoints.map (Cv.πD ≫ Cv.d))
        (stabilizer (rationalPoints P.D) R.Y)
        (stabilizer (rationalPoints Cv.cover) (X₀.image (label B₀ y x c)))
        (R.atRep c).a R.orbit.ν (m (label B₀ y x c)).ν) : N.ClassPoint S δ B₀ y x where
  original := K.unitData O N δ
  realizes := ev
  ambient := E.ambient
  level := E.level
  Y := R.Y
  regular := R.regular
  nilpotent := Y.log.1
  stabilizer_eq := Y.moved h A
  orbit := R.orbit
  push := O.push
  support := Y.support h
  test := Y.test h
  discriminant := Y.discriminant
  weight := restrict Z E
  r := R.r
  incl := Y.incl
  normal := (coverGroup A Cv).1
  trivial := K.cover
  le := Y.levi.le A
  comap := Y.levi.comap A
  image := Y.levi.image A
  generates := Y.levi.generates A
  lifts := R.lifts
  normalization := hn

end TwistLevel

variable [IsAffineHom M.X.hom] [∀ y, Fintype (J y)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- Evaluate the original distributions in a chart for one twist. It
suffices to know their integral formula with mass one on the largest
compact subgroup of each original stabilizer. -/
theorem expansion_at (hc : ToralOrbitClosedStatement.{u})
    (hp : CoverLieProjectionStatement.{u}) (hr : CoverReductionStatement.{u})
    (ht : CoverTorusMeasuresStatement.{u}) (h : HasExponentialDecomposition T i j)
    (hq : Q.Comparison) (Z : A.CoverCells D)
    (R₀ : ∀ x, ClassChart B₀ y x) (Y : ∀ x, JordanPointWithInclusions S E (R₀ x))
    (K : ∀ x, TwistLevel (Y x)) (hu : ∀ x, CompactUnit (R₀ x).orbit.dh)
    (ev : ∀ x (O : OrbitPair S E (R₀ x)), CompactUnit O.original.dh → (K x).Evaluation Z O) :
    ∃ (W : Z.Heights) (m : ∀ c, OrbitMeasure (groupHaar D.S)
        (stabilizer (rationalPoints Cv.cover) (X₀.image c))) (N : W.Measures X₀ m),
      ClassChart.NormalizedAt R₀ m ∧ ∀ δ, (N.descent S δ B₀).IntegralAt y := by
  obtain ⟨W⟩ := Z.exists_heights
  obtain ⟨m, hm, ⟨N⟩⟩ := ClassChart.choose_at R₀ hp hr ht W
  refine ⟨W, m, N, hm, fun δ x => ?_⟩
  obtain ⟨d⟩ := (Y x).transport h A
  obtain ⟨O, -⟩ := d.exists_pair
  have hev := ev x O (d.standard O (hu x)).1
  exact ((K x).classPoint O N δ h hev (hm x)).term cellFace hc hp classIntegral hq

end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
