import Langlands.Stabilization.Ordinary.Spectral.HeightFibreTrace
import Langlands.Stabilization.Ordinary.Spectral.ColumnComparison

/-! Integrating ordinary columns at the height of the whole convolution. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 6600

open Finset MeasureTheory Langlands.TraceFormula.Ordinary Langlands.Global
open scoped Classical CategoryTheory.MonObj CompactlySupported

namespace Langlands.Stabilization.Ordinary.Spectral.FibreInversion

open KernelRank LocalHeightProduct
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  CentralDatum.Level.Measures.haar CentralDatum.Level.secondCountableDomain Slicing.finite

universe l

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} {D : L.CharacterData.{0,l}} {M : S.Levi} {P : FibreInversion D M}
    {j : P.Choices} {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (A : P.HeightCuts j ν)

local notation "J" => L.atLevi M

namespace HeightCuts

/-- An ordinary column comparison after integration, for one level test. -/
def IntegratedColumn (a : P.Labels) (d : L.Rep M →₀ ℂ) (f : L.Tests M) : Prop :=
  let z := fun x => P.column j (A.cut x) a (P.inducingTensor j f)
  Integrable z ν ∧ (∫ x, z x ∂ν) = Finsupp.linearCombination ℂ (D.ordinary M) d f

theorem row (hz : ∀ v, (P.place v).Supported (j v))
    (d : P.Labels → L.Rep M →₀ ℂ) (f : L.Tests M)
    (h : ∀ a, P.productEntry j a ≠ 0 → A.IntegratedColumn a (d a) f) :
    P.row j f = Finsupp.linearCombination ℂ (D.ordinary M) (P.assemble d j) f := by
  let b (a : P.Labels) (x : X) := P.productEntry j a * P.column j (A.cut x) a (P.inducingTensor j f)
  have hb (a) : Integrable (b a) ν ∧ (∫ x, b a x ∂ν) =
      P.productEntry j a * Finsupp.linearCombination ℂ (D.ordinary M) (d a) f := by
    by_cases ha : P.productEntry j a = 0
    · simp [b, ha]
    obtain ⟨hi,he⟩ := h a ha
    refine ⟨hi.const_mul _,?_⟩
    unfold b
    rw [integral_const_mul, he]
  refine (P.row_of_density ν j f (fun x => ∑ a, b a x) (A.dominated f) A.measure
    (A.expansion hz f)).2.trans ?_
  rw [integral_finsetSum _ (fun a _ => (hb a).1)]
  simp only [assemble, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun a _ => (hb a).2

variable {Q : ∀ v : (L.atLevi M).V, Factors (PlaceGroupPoints F (B.group M).G v.val)}
    (R : Factors.Realization (D.measures M) Q)

/-- Neither the test maps nor the ordinary column profiles need be the same
for different branches. Only their proposed integrated rows are used. -/
theorem identify (ho : ∀ v, OuterFamily (Q v).restricted)
    (hz : ∀ v, (P.place v).Supported (j v)) (d : P.Labels → L.Rep M →₀ ℂ)
    (h : ∀ a, P.productEntry j a ≠ 0 → ∀ (i : Factors.OuterIndex Q) (k : Factors.Index Q),
      A.IntegratedColumn a (d a) ((R.level (Factors.forget i)).test (LevelKernel.middle R.level k))) :
    (P.branch j).T.delta = P.assemble d j := by
  apply R.coefficients_ext (D.traceable M) ho
  intro i k
  have he := A.row hz d _ (fun a ha => h a ha i k)
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, P.row_apply] at he ⊢
  exact he

variable (dy : ∀ v, Measure (localKernel (L.atLevi M) v)) [∀ v, (dy v).IsHaarMeasure]
    (s : Base (L.atLevi M) → (L.atLevi M).Domain)
    [MeasurableSpace (Base (L.atLevi M))] {base : Measure (Base (L.atLevi M))}
    (C : P.HeightCuts j base)

/-- Local traces for the restriction of the entire test to its height fibre. -/
def FullColumn (a : P.Labels) (d : L.Rep M →₀ ℂ) : Prop :=
  ∀ (i : Factors.OuterIndex Q) (k : Factors.Index Q),
    let K := R.level (Factors.forget i)
    let b := LevelKernel.middle R.level k
    let f := outerProduct (D.measures M) K.kernel b
    ∀ᵐ x ∂base, P.column j (C.cut x) a (P.inducingTensor j (K.test b)) =
      ∑ π ∈ d.support, d π * fibreTrace J dy π f (s x)

theorem integrated_of_full [SFinite base]
    (hp : MeasurePreserving (fibres J dy s).point (base.prod (Measure.pi dy)) (D.measures M).dg)
    (a : P.Labels) (d : L.Rep M →₀ ℂ) (h : C.FullColumn R dy s a d)
    (i : Factors.OuterIndex Q) (k : Factors.Index Q) :
    C.IntegratedColumn a d ((R.level (Factors.forget i)).test (LevelKernel.middle R.level k)) := by
  let K := R.level (Factors.forget i)
  let b := LevelKernel.middle R.level k
  let f := outerProduct (D.measures M) K.kernel b
  let z (π : L.Rep M) (x) := d π * fibreTrace J dy π f (s x)
  have hh (π : L.Rep M) := trace_pair dy R s hp π (D.traceable M π) (Factors.forget i) b
  have hi (π : L.Rep M) : Integrable (z π) base := (hh π).1.const_mul _
  have he (π : L.Rep M) : (∫ x, z π x ∂base) = d π * D.ordinary M π (K.test b) := by
    unfold z
    rw [integral_const_mul]
    exact congrArg (d π * ·) (hh π).2
  have hc : (fun x => P.column j (C.cut x) a (P.inducingTensor j (K.test b))) =ᵐ[base]
      fun x => ∑ π ∈ d.support, z π x := h i k
  refine ⟨(integrable_finsetSum _ (fun π _ => hi π)).congr hc.symm,
    (integral_congr_ae hc).trans ?_⟩
  rw [integral_finsetSum _ (fun π _ => hi π)]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun π _ => he π

variable {E : NumberField.InfinitePlace F → Type} [∀ w, Ring (E w)]
    [∀ w, Algebra ℝ (E w)] [∀ w, FiniteDimensional ℝ (E w)] [∀ w, TopologicalSpace (E w)]
    [∀ w, IsModuleTopology ℝ (E w)]

theorem identify_full [BorelSpace (Base J)] (T : LevelModel (E := E) J)
    (hs : Measurable s) (hr : Function.RightInverse s (label J))
    (A : P.HeightCuts j (slicing J dy (D.measures M) (levi_reductive B M)).base)
    (hz : ∀ v, (P.place v).Supported (j v)) (d : P.Labels → L.Rep M →₀ ℂ)
    (h : ∀ a, P.productEntry j a ≠ 0 → A.FullColumn
      (T.realization (D.measures M) (B.group M).smooth (levi_reductive B M)) dy s a (d a)) :
    (P.branch j).T.delta = P.assemble d j := by
  let W := slicing J dy (D.measures M) (levi_reductive B M)
  let R := T.realization (D.measures M) (B.group M).smooth (levi_reductive B M)
  exact A.identify R (mixed_outer T.R T.U J) hz d (fun a ha =>
    A.integrated_of_full R dy s (W.preserving hs hr) a (d a) (h a ha))

end HeightCuts
end Langlands.Stabilization.Ordinary.Spectral.FibreInversion

#check Langlands.Stabilization.Ordinary.Spectral.FibreInversion.HeightCuts.IntegratedColumn
#check Langlands.Stabilization.Ordinary.Spectral.FibreInversion.HeightCuts.FullColumn
