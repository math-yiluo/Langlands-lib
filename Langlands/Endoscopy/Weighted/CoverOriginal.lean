import Langlands.Endoscopy.Weighted.CoverOrbit
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Endoscopy.Weighted.CentralizerPositivityProof
import Langlands.Endoscopy.Weighted.CellFaceProof
import Langlands.Endoscopy.Weighted.ClassIntegralProof

/-! # Original twisted integrals in the centralizer arrangement -/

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

private theorem eq_of_subgroup {I : Subgroup Q.R.G} (n n' : OrbitMeasure Q.R.measure.μ I)
    (he : n.dh = n'.dh) : n = n' := by
  have := Q.top.t2
  have := Q.top.lc
  have := Q.top.sc
  rcases n with ⟨hc, m, ν, hν⟩
  rcases n' with ⟨_, m', ν', hν'⟩
  change m = m' at he
  subst m'
  have h := hν.unique hc hν'
  cases h
  rfl

/-- The normalization fixes the quotient measures on both group orbits. -/
theorem OrbitPair.unique (O O' : OrbitPair S E R) : O = O' := by
  have hm : O.moved.dh = O'.moved.dh :=
    (MeasurableEmbedding.subtype_coe O.moved.closed.measurableSet).map_injective
      (O.push.trans O'.push.symm)
  have ho : O.original.dh = O'.original.dh :=
    (S.shift ⟨y,x⟩).toHomeomorph.measurableEmbedding.map_injective
      (O.transport.map_eq.trans (hm.trans O'.transport.map_eq.symm))
  have e := eq_of_subgroup (Q := Q) O.original O'.original ho
  have e' := eq_of_subgroup (Q := Q) O.moved O'.moved hm
  cases O
  cases O'
  simp only at e e'
  cases e
  cases e'
  rfl

/-- Compatibility of the original twisted unit, Levi and character with a
change of coordinates at a Jordan point. -/
structure Level (Y : JordanPoint S E R) : Prop where
  compact : V.K = Q.R.measure.K
  origin : V.origin ∈ Q.R.coset
  levi : Q.M = (rationalPoints.map m₀).range.map E.ambient.toMonoidHom
  trivial : ∀ t : S.original ⟨y,x⟩, B₀.ω t = 1
  unit : ∀ k ∈ V.K, B₀.ω k = 1
  cover : ∀ z, B₀.ω (E.ambient (rationalPoints.map P.incl (rationalPoints.map (Cv.πD ≫ Cv.d) z))) = 1

namespace Level

variable [IsAffineHom M.X.hom] {Y : JordanPoint S E R} (K : Level Y)

/-- The full twisted weight in the coordinates of the regular presentation. -/
def weight (Z : A.CoverCells D) (E : TwistChart U V) (g : Q.R.G) :=
  twistedWeight A.R' (A.Rr'.subtorusSpace A.V'.f) (Z.CH.twisted.height (E.ambient.symm g))

omit [IsAffineHom M.X.hom] in
theorem restrict (Z : A.CoverCells D) (E : TwistChart U V) (t : rationalPoints P.D) :
    Z.weight t = weight Z E (E.ambient (rationalPoints.map P.incl t)) := by
  rw [weight, E.ambient.symm_apply_apply]
  rfl

include K in
theorem left (Z : A.CoverCells D) (a : Q.R.G) (ha : a ∈ Q.M) (g : Q.R.G) :
    weight Z E (a * g) = weight Z E g := by
  rw [K.levi, ← Z.actual.2.2.1] at ha
  obtain ⟨_, ⟨t,rfl⟩,rfl⟩ := ha
  have hp := (centralizerPositivityStatement T P C L A (unitOfModel C.model) Z.CH Z.actual).1
  have hw := fun g => Z.CH.twisted.centered_weight A.rootSet' A.leviSpace' g (hp g)
  change weight Z E (E.ambient (Z.CH.twisted.embedM t) * g) = _
  rw [weight, weight, map_mul, E.ambient.symm_apply_apply, ← hw, ← hw, Z.CH.twisted.centered_left]

theorem right (Z : A.CoverCells D) (E : TwistChart U V) (g k : Q.R.G) (hk : k ∈ V.K) :
    weight Z E (g * k) = weight Z E g := by
  have he : E.ambient.symm k ∈ U.K := (E.mem _).mp (by rwa [E.ambient.apply_symm_apply])
  rw [weight, weight, map_mul, Z.CH.twisted.height_right _ he]

/-- The integrand at the original representative, using the transported
Iwasawa heights. It is independent of the measures and the transfer factors. -/
def integrand (K : Level Y) (Z : A.CoverCells D) (f : Q.R.X → ℂ) :=
  twistedIntegrand Q.R.space ((Q.sums q).δ (S.label ⟨y,x⟩)) (S.original ⟨y,x⟩)
    ((Q.sums q).le_full _) B₀.ω K.trivial f (weight Z E)
    (fun t => K.left Z _ (ClassDescent.UnitData.original_mem t))

/-- Representation of the original distribution on compactly supported,
locally constant tests in the group measures of an orbit pair. -/
def Evaluation (K : Level Y) (Z : A.CoverCells D) (O : OrbitPair S E R) : Prop :=
  letI := Q.top.topX
  ∀ f : Q.R.X → ℂ, IsLocallyConstant f → HasCompactSupport f →
    Integrable (K.integrand Z f) O.original.ν ∧
    Q.R.J Q.R.measure.μ f (Q.A.eval (Q.index q (S.label ⟨y,x⟩))) =
      (twistedDiscriminantFactor F Y.action : ℂ) * ∫ p, K.integrand Z f p ∂O.original.ν

set_option maxHeartbeats 800000 in
/-- The original integral in the format for restriction to a connected centralizer. -/
def unitData (K : Level Y) (O : OrbitPair S E R) (N : W.Measures X₀ m)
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
def classPoint (K : Level Y) (O : OrbitPair S E R) (N : W.Measures X₀ m)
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

/-- It suffices to check the distribution in one compatible pair of measures. -/
theorem evaluation_iff (K : Level Y) (Z : A.CoverCells D)
    (h : HasExponentialDecomposition T i j) :
    (∀ O, K.Evaluation Z O) ↔ ∃ O, K.Evaluation Z O := by
  constructor
  · obtain ⟨O⟩ := Y.exists_pair h A
    exact fun he => ⟨O, he O⟩
  · rintro ⟨O, he⟩ O'
    rwa [O'.unique O]

end Level

variable [IsAffineHom M.X.hom] [∀ y, Fintype (J y)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- With the original distributions realized in the chart measures, the
same family of Levi faces and covering measures evaluates every integral,
independently of the transfer factors assigned to the Lie classes. -/
theorem original_expansion (hc : ToralOrbitClosedStatement.{u})
    (hp : CoverLieProjectionStatement.{u}) (hr : CoverReductionStatement.{u})
    (ht : CoverTorusMeasuresStatement.{u}) (h : HasExponentialDecomposition T i j)
    (hq : Q.Comparison) (Z : A.CoverCells D)
    (E : Fin n → TwistChart U V) (R : ∀ y x, ClassChart B₀ y x)
    (Y : ∀ y x, JordanPoint S (E y) (R y x)) (K : ∀ y x, Level (Y y x))
    (hag : ClassChart.Agrees R)
    (ev : ∀ y x (O : OrbitPair S (E y) (R y x)), (K y x).Evaluation Z O) :
    ∃ (W : Z.Heights) (m : ∀ c, OrbitMeasure (groupHaar D.S)
        (stabilizer (rationalPoints Cv.cover) (X₀.image c))) (N : W.Measures X₀ m),
      ClassChart.Normalized R m ∧ ∀ δ, (N.descent S δ B₀).IntegralExpansion := by
  obtain ⟨W⟩ := Z.exists_heights
  obtain ⟨m, hm, ⟨N⟩⟩ := ClassChart.choose_faces S R hp hr ht W hag
  refine ⟨W, m, N, hm, fun δ => ?_⟩
  let O := fun y x => Classical.choice ((Y y x).exists_pair h A)
  exact ClassPoint.expansion cellFace hc hp classIntegral hq
    (fun y x => (K y x).classPoint (O y x) N δ h (ev y x (O y x)) (hm y x))

end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
