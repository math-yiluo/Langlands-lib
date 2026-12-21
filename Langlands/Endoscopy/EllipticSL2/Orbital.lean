import Langlands.Endoscopy.EllipticSL2.RootCover
import Langlands.TraceFormula.TwistedOrbital

/-! # The two rational classes and their left quotient orbital integrals -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.QuotientIntegration Langlands.LocalClassField Langlands.TraceFormula

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [Field F] {d : F}

/-- Representatives of the two classes when `u` is outside the norm subgroup. -/
def orbitRep (z : Torus d) (u : Fˣ) : Bool → SL(2, F)
  | false => embed d z
  | true => scaled z u

/-- Rational conjugacy classes in the trace fibre. -/
abbrev matrixClasses (z : Torus d) :=
  Quotient (Setoid.comap (fun δ : {δ : SL(2, F) // δ.val.trace = (embed d z).val.trace} => δ.val)
    (IsConj.setoid (SL(2, F))))

theorem orbitRep_trace (z : Torus d) (u : Fˣ) (i : Bool) :
    (orbitRep z u i).val.trace = (embed d z).val.trace := by
  cases i
  · rfl
  · rw [Matrix.trace_fin_two, Matrix.trace_fin_two]; rfl

def orbitClass (z : Torus d) (u : Fˣ) (i : Bool) : matrixClasses z :=
  Quotient.mk _ ⟨orbitRep z u i, orbitRep_trace z u i⟩

section Local

variable [Fact (¬ IsSquare d)] (hl : LocalClasses d)

include hl in
theorem exists_nonNorm : ∃ u : Fˣ, u ∉ normSubgroup d := by
  obtain ⟨e, _⟩ := hl.1
  obtain ⟨q, hq⟩ := e.surjective (-1)
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨u, fun h => ?_⟩
  change u ∈ (Units.map (Algebra.norm F (S := Extension d))).range at h
  rw [(QuotientGroup.eq_one_iff _).mpr h, map_one] at hq
  norm_num at hq

variable {z : Torus d} (hz : z.val.val.im ≠ 0) {u : Fˣ} (hu : u ∉ normSubgroup d)

include hl hz hu in
theorem orbitClass_bijective : Function.Bijective (orbitClass z u) := by
  have hc := (hl.2 z hz).2.2.2.1 u hu
  have hn : ¬ IsConj (embed d z) (scaled z u) :=
    fun h => (hc ⟨_, orbitRep_trace z u true⟩).mp h (IsConj.refl _)
  constructor
  · intro i j h
    have he : IsConj (orbitRep z u i) (orbitRep z u j) := Quotient.exact h
    cases i <;> cases j
    · rfl
    · exact (hn he).elim
    · exact (hn he.symm).elim
    · rfl
  · refine Quotient.ind fun δ => ?_
    by_cases h : IsConj (embed d z) δ.val
    · exact ⟨false, Quotient.sound h⟩
    · exact ⟨true, Quotient.sound (not_not.mp (mt (hc δ).mpr h))⟩

/-- The index is `false` on the reference class and `true` on the other. -/
def orbitEquiv (hl : LocalClasses d) {z : Torus d} (hz : z.val.val.im ≠ 0)
    {u : Fˣ} (hu : u ∉ normSubgroup d) : Bool ≃ matrixClasses z :=
  Equiv.ofBijective _ (orbitClass_bijective hl hz hu)

include hl hz hu in
theorem orbitRep_sign (i : Bool) : classSign z (orbitRep z u i) = if i then -1 else 1 := by
  cases i
  · rw [orbitRep, classSign_eq]
    change normWeight d (z.val.val.im / z.val.val.im) = 1
    rw [div_self hz, normWeight_one]
  · rw [orbitRep, ((hl.2 z hz).2.2.1 u).2, normSign]
    exact ite_eq_right hu

end Local

/-- Centralizer and actual left quotient in the identity twist. -/
abbrev orbitCentralizer (δ : SL(2, F)) := twistedCentralizer (MonoidHom.id _) δ

abbrev orbitQuotient (δ : SL(2, F)) := LeftQuotient (orbitCentralizer δ)

variable [TopologicalSpace F]

local instance (priority := high) orbitMeasurable (δ : SL(2, F)) :
    MeasurableSpace (orbitQuotient δ) := borel _

local instance orbitBorel (δ : SL(2, F)) : BorelSpace (orbitQuotient δ) := ⟨rfl⟩

/-- One quotient measure for each representative, on its own left quotient. -/
abbrev OrbitMeasures (z : Torus d) (u : Fˣ) := ∀ i, Measure (orbitQuotient (orbitRep z u i))

variable {z : Torus d} {u : Fˣ} (ν : OrbitMeasures z u) (f : SL(2, F) → ℂ)

/-- Use the same group Haar measure and the same torus measure on both sides.
Equality of the ambient pushforwards specifies the measures on the two centralizers. -/
def CompatibleOrbits [IsTopologicalGroup (SL(2, F))] [MeasurableSpace (SL(2, F))]
    [BorelSpace (SL(2, F))] [MeasurableSpace (Torus d)]
    (μ : Measure (SL(2, F))) (dt : Measure (Torus d)) (ν : OrbitMeasures z u) : Prop :=
  μ.IsHaarMeasure ∧ ∀ i : Bool,
    let C := orbitCentralizer (orbitRep z u i)
    ∃ dc : Measure C, dc.IsHaarMeasure ∧ ∃ _ : dc.IsMulRightInvariant,
      Measurable (fun w : Torus d => orbitRep w u i) ∧
      dc.map (fun c : C => c.val) = dt.map (fun w => orbitRep w u i) ∧ IsCompatible C μ dc (ν i)

def PairIntegrable (ν : OrbitMeasures z u) (f : SL(2, F) → ℂ) : Prop :=
  ∀ i, Integrable (twistedOrbitFunction (MonoidHom.id _) (orbitRep z u i) f) (ν i)

def orbitValue (i : Bool) : ℂ := orbitalIntegral (orbitRep z u i) (ν i) f

/-- Weighted sum on the two actual quotients. -/
def orbitSum (w : SL(2, F) → ℂ) : ℂ := ∑ i : Bool, w (orbitRep z u i) * orbitValue ν f i

/-- Unnormalized quadratic orbital integral in the two-class presentation. -/
def orbitalDifference : ℂ := orbitValue ν f false - orbitValue ν f true

variable [Fact (¬ IsSquare d)] (hl : LocalClasses d) (hz : z.val.val.im ≠ 0)
  (hu : u ∉ normSubgroup d)

include hl hz hu in
theorem orbitSum_classSign : orbitSum ν f (classSign z) = orbitalDifference ν f := by
  rw [orbitSum, Fintype.sum_bool, orbitRep_sign hl hz hu, orbitRep_sign hl hz hu,
    orbitalDifference]
  simp; ring

include hl hz hu in
theorem orbitSum_factor (v : AbsoluteValue F ℝ) (L : ℂ) :
    orbitSum ν f (factor v L z) = baseFactor v L z * orbitalDifference ν f := by
  rw [← orbitSum_classSign ν f hl hz hu, orbitSum, orbitSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [factor, ite_eq_left (show Matches z (orbitRep z u i) from ⟨hz, orbitRep_trace z u i⟩),
    mul_assoc]

end Langlands.Endoscopy.EllipticSL2
