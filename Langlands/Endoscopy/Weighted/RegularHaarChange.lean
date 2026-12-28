import Langlands.Endoscopy.Weighted.InducedRegular

/-! # Changing the connected Haar measure on a regular row -/

noncomputable section
open MeasureTheory Langlands.Endoscopy.SimultaneousTransfer Langlands.QuotientIntegration
open scoped NNReal

namespace Langlands.Endoscopy.Weighted
universe u v w t e l

section
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {B : TwistedSpace G X} {U : TwistedUnit B}
  {H : Subgroup G} [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  {dg : Measure G} {dh : Measure H} [dh.IsMulRightInvariant]
  {ν : Measure (LeftQuotient H)}

theorem UnitQuotientMeasures.divide (h : UnitQuotientMeasures B U H dg dh ν)
    {a : ℝ≥0} (ha : 0 < a) :
    UnitQuotientMeasures B U H dg (a⁻¹ • dh) (a • ν) := by
  have := h.centralizer
  refine ⟨h.closed, h.ambient, Measure.IsHaarMeasure.nnreal_smul _ (inv_ne_zero ha.ne'),
    h.mass, ?_⟩
  have hc := h.compatible
  have eq (g : G → ℂ) : quotientAverage H (a⁻¹ • dh) g =
      fun q => a⁻¹ • quotientAverage H dh g q := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rw [quotientAverage_mk, quotientAverage_mk, integral_smul_nnreal_measure]
  constructor
  · intro h0
    apply hc.nonzero
    rw [← inv_smul_smul₀ ha.ne' ν, h0, smul_zero]
  · have := hc.regular
    infer_instance
  · exact fun x => (hc.right_invariant x).smul_measure a
  · intro g hg hs
    rw [eq]
    exact ((hc.averaging_integrable g hg hs).smul ((a⁻¹ : ℝ≥0) : ℝ)).smul_measure_nnreal
  · intro g hg hs
    rw [eq, integral_smul_nnreal_measure]
    simp only [NNReal.smul_def, NNReal.coe_inv]
    rw [integral_smul, smul_inv_smul₀ (show (a : ℝ) ≠ 0 by exact_mod_cast ha.ne')]
    exact hc.integral_formula g hg hs

end

namespace Unramified
variable {A : Tests.{u,v}} {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {a : ℝ≥0}

/-- The same ambient test and Haar measure with the weighted distribution
multiplied by the reciprocal change of stabilizer measure. -/
abbrev Ordinary.divideStabilizer (R : Ordinary A) (a : ℝ≥0) : Ordinary A :=
  { R with J := fun dg => (a : ℂ) • R.J dg }

set_option maxHeartbeats 900000 in
theorem IsUnitEvaluation.divide {R : Ordinary A} [tX : TopologicalSpace R.X]
    {γ : Module.Dual ℂ A.Q} {δ : R.X} {H : Subgroup R.G} {z : ℂ}
    (h : IsUnitEvaluation.{u,v,e,t,l} F R γ δ H z) (ha : 0 < a) :
    @IsUnitEvaluation.{u,v,e,t,l} F _ _ _ _ A (R.divideStabilizer a) tX γ δ H
      ((a : ℂ) * z) := by
  obtain ⟨U, hK, ho, L, add, mod, dim, σ, hH, mh, bh, mq, bq, dg, dh, dh', _, _, ν, ν', C, ω, hω,
    E, norm, inner, fin, Φ, S, height, hv, h₁, h₂, hCo, hCc, hC, hJ, rfl⟩ := h
  dsimp only [IsUnitEvaluation, Ordinary.divideStabilizer]
  refine ⟨U, hK, ho, L, add, mod, dim, σ, hH, mh, bh, mq, bq, dg, a⁻¹ • dh,
    a⁻¹ • dh', inferInstance, inferInstance, a • ν, a • ν', C, ω, hω, E, norm, inner, fin,
    Φ, S, height, hv, h₁.divide ha, h₂.divide ha, hCo, hCc, ?_, ?_, ?_⟩
  · rw [Measure.smul_apply, Measure.smul_apply, hC]
  · intro f hf hs
    refine ⟨(hJ f hf hs).1.smul_measure_nnreal, ?_⟩
    rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
    exact (congrArg ((a : ℂ) * ·) (hJ f hf hs).2).trans (mul_left_comm _ _ _)
  · unfold twistedUnitIntegral
    rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, mul_left_comm]

namespace InducedRegular
variable (P : InducedRegular.{u,v,w,t,e,l} F) (j : P.L.rows.regular)

/-- Keep the full Levi matching and transfer, with only one argument
selected for the ambient comparison. -/
def rowMatching (a : ℝ≥0) : LeviMatching (P.R.divideStabilizer a) P.M P.B where
  X := P.L.X
  X' := P.L.X'
  M' := P.L.M'
  group := P.L.group
  top := P.L.top
  P := P.L.P
  Q := P.L.Q
  Diagram := P.L.Diagram
  ω := P.L.ω
  U := P.L.U
  incl := P.L.incl
  injective := P.L.injective
  conj := P.L.conj
  p := P.L.p
  q := P.L.q
  separates := P.L.separates
  allRows := P.L.allRows
  value := P.L.value
  ambient := {j.val}
  sub := Set.singleton_subset_iff.mpr (P.L.sub j.property)
  T := P.L.T
  transfer := P.L.transfer

/-- Only the transferred side of the active row changes. The auxiliary
ordinary distributions and their central averages are retained. -/
def divideAt (a : ℝ≥0) (ha : 0 < a) : InducedRegular.{u,v,w,t,e,l} F where
  A := P.A
  B := P.B
  R := P.R.divideStabilizer a
  top := { t2 := P.top.t2, lc := P.top.lc, sc := P.top.sc,
           topX := P.top.topX, space := P.top.space }
  M := P.M
  split := P.split
  levi := P.levi
  L := P.rowMatching j a
  rank := P.rank
  dim := P.dim
  bound := P.bound
  n := P.n
  size := P.size
  θ := P.θ
  finiteOrder := P.finiteOrder
  moving := P.moving
  scale := P.scale
  Z := P.Z
  comm := P.comm
  D := P.D
  elliptic := P.elliptic
  Y := P.Y
  tower := P.tower
  aux := P.aux
  root := P.root
  locus _ := P.locus j
  Rep _ := P.Rep j
  finite _ := P.finite j
  sums _ := { P.sums j with integral := fun r => (a : ℂ) * (P.sums j).integral r }
  index _ := P.index j
  abelian _ := P.abelian j
  contains _ := P.contains j
  diagrams i := by
    obtain ⟨i, hi⟩ := i
    change i = j.val at hi
    subst i
    exact P.diagrams j
  integrals _ r := @IsUnitEvaluation.divide _ _ _ _ _ _ _ _ P.top.topX _ _ _ _
    (P.integrals j r) ha
  raw _ := P.raw j
  averages i := by
    obtain ⟨i, hi⟩ := i
    change i = j.val at hi
    subst i
    exact P.averages j
  stable _ := P.stable j

def dividedIndex (a : ℝ≥0) (ha : 0 < a) : (P.divideAt j a ha).L.rows.regular :=
  ⟨j.val, Set.mem_singleton _⟩

theorem divided_transfer (a : ℝ≥0) (ha : 0 < a) :
    ((P.divideAt j a ha).sums (P.dividedIndex j a ha)).transferred =
      (a : ℂ) * (P.sums j).transferred := by
  unfold RegularSummands.transferred transferredRegularSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_div_assoc, mul_left_comm (a : ℂ)]
  rfl

end InducedRegular
end Unramified
end Langlands.Endoscopy.Weighted
