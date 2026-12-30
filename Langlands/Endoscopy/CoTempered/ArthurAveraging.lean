import Langlands.Endoscopy.CoTempered.ArthurSection

/-! # Tests of regular Arthur sections by algebraic functionals -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining MeasureTheory

universe g r

namespace ArthurSection

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D : Parabolic G} {Q : LeviParabolic D.M}
    (C : ArthurSection D Q)

/-- Conjugation on the quotient, sampled with a right invariant probability
on a compact open Levi subgroup. -/
structure Average (L : OpenSubgroup D.M) where
  compact : IsCompact (L : Set D.M)
  [meas : MeasurableSpace L]
  [borelL : BorelSpace L]
  ν : Measure L
  [prob : IsProbabilityMeasure ν]
  [right : ν.IsMulRightInvariant]
  act : WeylQuotient D.N Q.N 1 × L → WeylQuotient D.N Q.N 1
  conj : ∀ (u : Q.N) (k : L), ∃ v : Q.N, v.val = k.val.val * u.val * k.val.val⁻¹ ∧
    act (Quotient.mk _ u, k) = Quotient.mk _ v
  preserve : letI := C.measurable
    MeasurePreserving act (C.μ.prod ν) C.μ

/-- Arbitrarily small compact open Levi subgroups can be used to average
the chosen quotient measure under conjugation. -/
def Stable : Prop :=
  (letI := C.measurable
   SFinite C.μ) ∧
  ∀ U : OpenSubgroup D.M, ∃ L : OpenSubgroup D.M, L ≤ U ∧ Nonempty (C.Average L)

/-- A continued coefficient for any linear functional. The formula on the
convergence region is asserted only where its integral exists. -/
def Tested {V : Type r} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ D.M V) (F : SameLeviFamily D.M π) : Prop :=
  ∀ (f : D.sections π) (g : G) (ℓ : Module.Dual ℂ V),
    ∃ h : ℂ → ℂ, Meromorphic h ∧ AnalyticAt ℂ h 0 ∧
      h 0 = ℓ (Q.toParabolic.eval π (F D.toLevi Q f) g) ∧
      ∀ z ∈ C.region, ∀ a, C.Integral z (fun u =>
        Complex.exp (z * C.height (u * g)) * ℓ (D.eval π f (u * g))) a → h z = a

end ArthurSection

/-- Smooth tests suffice to identify any integrable algebraic test. -/
def ArthurAveragingStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D : Parabolic G} {Q : LeviParabolic D.M} {C : ArthurSection D Q}
    {V : Type r} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ D.M V}
    {F : SameLeviFamily D.M π}, IsSmooth π → C.Stable → C.Regular π F → C.Tested π F

end Langlands.Endoscopy.CoTempered
