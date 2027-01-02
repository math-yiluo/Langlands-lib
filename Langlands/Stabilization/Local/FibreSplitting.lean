import Langlands.Stabilization.Local.FibreInversion
import Langlands.Stabilization.Local.GeometricFibreSum

/-! # The geometric difference on one elliptic fibre, MW X.3.2 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ComplexConjugate

namespace Langlands.Stabilization.Local.FibreSplitting
open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.Data Endoscopy.Parameter
open GeometricIndices FibreInversion
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{0,0} F}
  {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {b : W → ComplexGL L.n} {A : EllipticCharts Z.X.α L b} {g : Regular Z.X.α}

/-- Representatives and quotient volume of a matching endoscopic class. -/
structure Target (e : XE A g) where
  [aff : IsAffine (A.charts e.1).group.X.left]
  [ft : LocallyOfFiniteType (A.charts e.1).group.X.hom]
  point : (A.charts e.1).Points g
  orbit : (A.charts e.1).orbitOf g point = e.2
  reps : StableRepresentatives (A.charts e.1).twist point.val
  centre : TwistedSplitComponent (A.charts e.1).twist
  model : RegularModel (A.charts e.1).twist point.val.val
  measure : EllipticMeasure centre point.val model
  positive : 0 < measure.quotient.ν.real Set.univ

variable (B : Z.RegularBlock)

/-- A common labelling by outer orbits on the endoscopic side and
regular transfer rows on the source side. -/
structure Fibre (A : EllipticCharts Z.X.α L b) (g : Regular Z.X.α) where
  mem : g.val ∈ Z.fiber B.base
  row : XE A g ≃ ↥B.chosen
  target : ∀ e : XE A g, Target e
  projects : ∀ e, let j := (row e).val
    ∃ I : ChartIso (A.charts e.1).twist (Z.Y (Z.top j.1)).θ,
      I.map (target e).point.val.val = (Z.Y (Z.top j.1)).E.project j.2.val.val
  a : TwistedSplitComponent Z.X.α
  d : ∀ i : Classes B, EllipticMeasure a i.val (Z.X.D.model i.val)
  centre : SplitCentreAction Z.X.α
  t : ℝ
  same : ∀ D : ↥A.data, dTheta (A.charts D).norm = t
  root : ∀ j : ↥B.chosen, dTheta (Z.main j.val.1).N = t
  unitary : ∀ j i, conj (B.matrix.delta j i) = (B.matrix.delta j i)⁻¹

variable {B} (H : Fibre B A g)

def count (e : XE A g) : ℕ := (H.target e).reps.reps.card

def volume (e : XE A g) : ℝ :=
  let _ := (H.target e).aff
  let _ := (H.target e).ft
  (H.target e).measure.quotient.ν.real Set.univ

def coefficient : Prop :=
  ∀ (e : XE A g) (i : Classes B), endoscopicCoefficient H.centre e.1.val =
    (Nat.card e.1.val.val.Out : ℝ)⁻¹ * (count H e : ℝ) * (volume H e)⁻¹ *
      (dTheta (A.charts e.1).norm)⁻¹ * (k i.val : ℝ)⁻¹ * fullVolume (H.d i)

variable {G : SourceSpace F} (M : SourceLevi G Z.X)

/-- One summand in the two splitting formulae, with a common coefficient. -/
structure Cut (B : Z.RegularBlock) where
  P : Side B
  Q : Side B
  left : SourceLevi G P.G
  right : SourceLevi G Q.G
  leftChart : ∀ z, left.L.chart.j (P.L.L.chart.j z) = M.L.chart.j z
  rightChart : ∀ z, right.L.chart.j (Q.L.L.chart.j z) = M.L.chart.j z
  weight : ℝ

variable {M} (laws : DescentLaws.{0}) (f h : G.tests.Q)

def ordinary (C : Cut M B) (i : Classes B) : ℂ :=
  conj (C.P.C.invariant.integral (Z.X.tests.eval i.val) (C.left.constant laws f)) *
    C.Q.C.invariant.integral (Z.X.tests.eval i.val) (C.right.constant laws h)

def transferred (C : Cut M B) (i : Classes B) : ℂ :=
  conj (C.P.source (C.left.constant laws f) i) * C.Q.source (C.right.constant laws h) i

def individual (C : Cut M B) (j : ↥B.chosen) : ℂ :=
  conj (C.P.target (C.left.constant laws f) j) * C.Q.target (C.right.constant laws h) j

variable {K : Type} [Fintype K] (C : K → Cut M B)

def source (i : Classes B) : ℂ := ∑ l, ((C l).weight : ℂ) * ordinary laws f h (C l) i

def target (e : XE A g) : ℂ :=
  ∑ l, ((C l).weight : ℂ) * individual laws f h (C l) (H.row e)

variable [Fintype ↥A.data] [∀ D : ↥A.data, Fintype ((A.charts D).Classes g)]
  [∀ D : ↥A.data, Fintype ((A.charts D).Orbits g)]

def difference : ℂ :=
  (∑ i, (iPrime (H.d i) : ℂ) * source laws f h C i) -
  ∑ D : ↥A.data, ∑ z : (A.charts D).Classes g,
    let e := fibrePair A g D z
    ((endoscopicCoefficient H.centre e.1.val * (count H e : ℝ)⁻¹ * volume H e : ℝ) : ℂ) *
      target H laws f h C e

def rational (fin : ∀ i : Classes B, Finite (X i.val)) : ℂ :=
  ∑ i, (iPrime (H.d i) : ℂ) * (source laws f h C i -
    ((H.t⁻¹ * (ratio B fin i)^2 : ℝ) : ℂ) * ∑ e : XE A g, target H laws f h C e)

def split : ℂ :=
  ∑ l, ((C l).weight : ℂ) * ∑ i, (iPrime (H.d i) : ℂ) *
    (ordinary laws f h (C l) i - transferred laws f h (C l) i)

def Statement : Prop :=
  MatchingClasses.{0} → GeometricFibreSumStatement.{0,0} → FibreInversion.Statement →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{0,0} F} (B : Z.RegularBlock)
    {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {b : W → ComplexGL L.n} {A : EllipticCharts Z.X.α L b} {g : Regular Z.X.α}
    [Fintype ↥A.data] [∀ D : ↥A.data, Fintype ((A.charts D).Classes g)]
    [∀ D : ↥A.data, Fintype ((A.charts D).Orbits g)] [∀ D : ↥A.data, Finite D.val.val.Out]
    (H : Fibre B A g), IsConnectedReductive Z.X.G → (∀ D : ↥A.data, (A.charts D).Free g) →
    coefficient H → ∃ fin : ∀ i : Classes B, Finite (X i.val),
    ∀ {G : SourceSpace F} {M : SourceLevi G Z.X} (laws : DescentLaws.{0}) (f h : G.tests.Q)
      {K : Type} [Fintype K] (C : K → Cut M B),
    difference H laws f h C = rational H laws f h C fin ∧
      rational H laws f h C fin = split H laws f h C

#check difference
#check rational
#check split
#check Statement

end Langlands.Stabilization.Local.FibreSplitting
