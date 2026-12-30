import Langlands.Endoscopy.CoTempered.FlagOuter

/-! # A normalized reflection in one moving variable -/

noncomputable section
open Filter _root_.Topology
open scoped NNReal
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Mixed Plancherel

universe g r
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

namespace Series

def singleParameter := exponents 1 (fun i : Fin 0 => i.elim0)

theorem singleParameter_surjective : Function.Surjective singleParameter := by
  intro p
  refine ⟨p (.inl 0), ?_⟩
  funext i
  rcases i with i|i
  · have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show i.val < 1 from i.isLt)))
    subst i
    simp [singleParameter,exponents]
  · exact i.elim0

variable {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] {K : OpenSubgroup G}
  {A : Series.{g,r,0} (Parameters 1 0) K} {w : Lift A.D A.D}

abbrev singleLine (A : Series.{g,r,0} (Parameters 1 0) K) := A.onLine (fun i : Fin 0 => i.elim0)

/-- The maximal series carries the actual lift and the identity map on
inducing vectors. Keep the quotient mass on the whole initial domain. -/
structure Single (A : Series.{g,r,0} (Parameters 1 0) K) (w : Lift A.D A.D) (c : ℝ≥0) where
  integral : A.IntegralData (A.translate w)
  lift : integral.change.w = w
  identify : ∀ p (v : A.A), integral.change.identify p v = v
  mass : ∀ z, (integral.J z).OrbitMass K c

namespace Single
variable {c : ℝ≥0} (S : A.Single w c)

def op (s : ℂ) : (A.singleLine.induced s).act.IntertwiningMap
    ((A.singleLine.translate w).induced s).act := S.integral.arrow (singleParameter s)

theorem initial : ∃ s, ∀ᶠ t in 𝓝 s, A.singleLine.χ t ∈ S.integral.Ω := by
  obtain ⟨s,hs⟩ := singleParameter_surjective S.integral.x
  have ha : AnalyticAt ℂ singleParameter s := by
    apply analyticAt_pi_iff.mpr
    rintro (i|i)
    · exact (analyticAt_id.add analyticAt_const).sub analyticAt_const
    · exact i.elim0
  have ht : Tendsto singleParameter (𝓝 s) (𝓝 S.integral.x) := hs ▸ ha.continuousAt
  exact ⟨s, ht.eventually S.integral.chamber⟩

theorem cleared : A.singleLine.ClearedValues (A.singleLine.translate w) S.op := by
  obtain ⟨s,hs⟩ := S.initial
  exact A.cleared_onLine (A.translate w) S.integral.arrow (e := fun i : Fin 0 => i.elim0)
    S.integral.rational.analytic ⟨s, S.integral.den_ne _ hs.self_of_nhds⟩ S.integral.rational.cleared

theorem regular (h : S.integral.rational.den (singleParameter 0) ≠ 0) :
    A.singleLine.RegularMap (A.singleLine.translate w) S.op :=
  A.regular_onLine (A.translate w) (fun i : Fin 0 => i.elim0) S.integral.arrow
    S.integral.rational.analytic h S.integral.rational.cleared

private theorem transport {D : Parabolic G} {π : SmoothRep.{0,g,r} ℂ D.M}
    {u v : Lift D D} (h : u = v) (J : StandardIntegral u π) (hm : J.OrbitMass K c) :
    ∃ I : StandardIntegral v π, I.OrbitMass K c ∧
      ∀ f x, (J.weyl f).1.1 x = (I.weyl f).1.1 x := by
  subst v
  exact ⟨J,hm,fun _ _ => rfl⟩

/-- The integral formula uses the same lift and orbit mass as the
reflection, at all group elements. -/
theorem eval (s : ℂ) (h : A.singleLine.χ s ∈ S.integral.Ω) :
    ∃ I : StandardIntegral w (A.singleLine.twisted s), I.OrbitMass K c ∧
      ∀ f x, (S.op s f).1.1 x = S.integral.scalar ⟨_,h⟩ • (I.weyl f).1.1 x := by
  obtain ⟨I,hI,he⟩ := transport S.lift (S.integral.J ⟨_,h⟩) (S.mass _)
  refine ⟨I,hI,?_⟩
  intro f x
  let p := singleParameter s
  refine (congrArg (fun y : ((A.translate w).induced p).Sec => y.1.1 x)
    (S.integral.integral p h f)).trans ?_
  exact congrArg (fun v : A.A => S.integral.scalar ⟨_,h⟩ • v)
    ((S.identify p _).trans (he f x))

variable {T : (A.translate w).NormChart}

/-- Change only the presentation of the translated norm characters. -/
def ofChart (hT : T = (A.translate w).normChart)
    (I : A.IntegralData ((A.translate w).withChart T))
    (hw : I.change.w = w) (hi : ∀ p (v : A.A), I.change.identify p v = v)
    (hm : ∀ z, (I.J z).OrbitMass K c) : A.Single w c where
  integral := I.targetChart hT
  lift := (I.targetChart_lift hT).trans hw
  identify p v := (I.targetChart_apply hT p v).trans (hi p v)
  mass := by subst T; exact hm

theorem ofChart_eval (hT : T = (A.translate w).normChart)
    (I : A.IntegralData ((A.translate w).withChart T))
    (hw : I.change.w = w) (hi : ∀ p (v : A.A), I.change.identify p v = v)
    (hm : ∀ z, (I.J z).OrbitMass K c)
    (s : ℂ) (h : A.singleLine.χ s ∈ I.Ω) :
    ∃ J : StandardIntegral w (A.singleLine.twisted s), J.OrbitMass K c ∧
      ∀ f x, ((ofChart hT I hw hi hm).op s f).1.1 x = I.scalar ⟨_,h⟩ • (J.weyl f).1.1 x := by
  subst T
  exact (ofChart rfl I hw hi hm).eval s h

theorem ofChart_scalar (hT : T = (A.translate w).normChart)
    (I : A.IntegralData ((A.translate w).withChart T))
    (hw : I.change.w = w) (hi : ∀ p (v : A.A), I.change.identify p v = v)
    (hm : ∀ z, (I.J z).OrbitMass K c)
    (φ : unramifiedCharacters A.ν → ℂ) (h : ∀ z, I.scalar z = φ z.val) :
    ∀ z, (ofChart hT I hw hi hm).integral.scalar z = φ z.val := by
  subst T
  exact h

end Single
end Series
end Langlands.Endoscopy.CoTempered.MainDiagram

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard

namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
universe u v
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {b : ℕ+} {k N : ℕ} {labels : Fin N → Coordinate b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] {e : Fin k → ℝ}

namespace Wing
variable (W : Wing B e) (D : Frame B)

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [Smooth G.X.hom] (hG : IsConnectedReductive G)

attribute [local instance] Wing.affine
variable (δ : rationalCharacters W.M) (π : SmoothRep.{0,u,v} ℂ (rationalPoints W.M))
  (C : FlagCompact G)

local notation "X₀" => node W hG δ π
local notation "I₀" => series W hG δ π C

open BlockOrders

def outerLabel : Coordinate b k → Coordinate 1 0
  | .pos _ => .pos 0
  | .neg _ => .neg 0
  | _ => .zero

theorem outerLabel_wing (x : Coordinate b k) : (outerLabel x).wing = x.wing := by
  cases x <;> rfl

def reflection : (X₀).Reflection := ⟨D.g, action W D, action_comp W D⟩

local notation "R₀" => reflection W D hG δ π
local notation "L₀" => outerLabel ∘ labels
local notation "e₀" => fun i : Fin 0 => (i.elim0 : ℝ)
local notation "s₀" => bottom (exponent (L₀) (e₀)) (wings (L₀))
local notation "t₀" => bottom (exponent (L₀) (e₀)) (-(wings (L₀)))

/-- The data for the entire outer reflection are a single ordered edge.
Its two orders reverse the wings and disregard the inner exponents. -/
abbrev Edge := FlagSeries.OrderedEdge hG (L₀) ((R₀).move C) (s₀) (t₀)

variable (d : Edge W D hG δ π C) (ha : π.IsAdmissible) (hl : π.HasFiniteLength)

local notation "step₀" => (show DiagramStep (L₀) (e₀) (s₀) (t₀) from .inr ⟨rfl,rfl⟩)
local notation "p₀" => parabolicLeviPointHomeomorph (presentation W hG)
omit [Mono ρ.hom.hom] [ValuativeRel F] [IsNonarchimedeanLocalField F] [Smooth G.X.hom] in
theorem node_admissible (h : π.IsAdmissible) : (X₀).π.IsAdmissible :=
  isAdmissible_comp_continuousMulEquiv π.representation (p₀).symm h

omit [Mono ρ.hom.hom] [ValuativeRel F] [IsNonarchimedeanLocalField F] [Smooth G.X.hom] in
theorem node_length (h : π.HasFiniteLength) : (X₀).π.HasFiniteLength :=
  SmoothRep.pullbackFunctor_preservesFiniteLength (p₀).symm π h

local notation "ha₀" => node_admissible W hG δ π ha
local notation "hl₀" => node_length W hG δ π hl

section
variable {X : FlagSeries.{u,v} G 1 0} (R : X.Reflection)
  {labels' : Fin N → Coordinate 1 0} {s t : Fin N → ℤ}
  (d' : FlagSeries.OrderedEdge hG labels' (R.move C) s t)
  (step : DiagramStep labels' (e₀) s t) (adm : X.π.IsAdmissible) (len : X.π.HasFiniteLength)
local notation "w₀" => X.lift X C R.g R.i R.hi
local notation "J₀" => d'.integral (e₀) step adm len

def ofEdge : (X.series C).Single (w₀) d'.data.mass :=
  Series.Single.ofChart (A := X.series C) (w := w₀) (T := R.chart C) (R.chart_eq C)
    (J₀) rfl (fun _ _ => rfl) (d'.orbitMass (e₀) step adm len)

theorem ofEdge_scalar (z : (ofEdge hG C R d' step adm len).integral.Ω) :
    (ofEdge hG C R d' step adm len).integral.scalar z = d'.data.num.val z.val / d'.data.den.val z.val :=
  Series.Single.ofChart_scalar (A := X.series C) (w := w₀) (T := R.chart C) (R.chart_eq C)
    (J₀) rfl (fun _ _ => rfl) (d'.orbitMass (e₀) step adm len)
    (fun x => d'.data.num.val x / d'.data.den.val x) (fun _ => rfl) z

end

/-- The reflected character chart produces a rational family on the
actual translate by the frame representative. -/
def single : ((X₀).series C).Single (lift W D hG δ π C) d.data.mass :=
  ofEdge hG C (R₀) d (step₀) (ha₀) (hl₀)

local notation "S₀" => single W D hG δ π C d ha hl
theorem scalar (z : (S₀).integral.Ω) :
    (S₀).integral.scalar z = d.data.num.val z.val / d.data.den.val z.val :=
  ofEdge_scalar hG C (R₀) d (step₀) (ha₀) (hl₀) z

end Wing
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus
