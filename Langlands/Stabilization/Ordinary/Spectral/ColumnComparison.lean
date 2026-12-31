import Langlands.Stabilization.Ordinary.Spectral.LocalColumns
import Langlands.Stabilization.Ordinary.Spectral.TensorRows
import Langlands.Stabilization.Ordinary.Spectral.HeightDomination

/-! Identification of compound coefficients through ordinary local columns. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 7200

open Finset MeasureTheory Langlands.TraceFormula.Ordinary Langlands.Global
open Langlands.Stabilization.Local.WeightedCharacters.SemiGlobal
open scoped Classical CategoryTheory.MonObj Topology TensorProduct

namespace Langlands.Stabilization.Ordinary.Spectral.FibreInversion

open KernelRank LocalHeightProduct CompoundBranch CompoundBranch.HeightLimit
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  CentralDatum.Level.Measures.haar CentralDatum.Level.secondCountableDomain Slicing.finite

universe l

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} {D : L.CharacterData.{0,l}} {M : S.Levi} (P : FibreInversion D M)
    (j : P.Choices) {X : Type*} [MeasurableSpace X] (ν : Measure X)

local notation "J" => L.atLevi M

def inducingTensor (f : L.Tests M) : P.OrbitalTensor j :=
  orbital (P.branch j) (P.branch j).bottom (move (P.branch j).bottom_eq f) (P.fibre j).m

/-- Local compatibility is required one class at a time, independently of the
ordinary representations whose rows are to be identified. -/
structure HeightCuts where
  point : X → (P.branch j).Q.H
  measure : MeasurePreserving point ν (P.branch j).Q.μ
  cut : X → P.Cuts j
  stable : ∀ w q, ∀ᵐ x ∂ν,
    (P.fibre j).form (point x) w ((P.fibre j).m w) q =
      (P.place (P.loc j w)).row (j (P.loc j w)) (cut x w q)
  exponent : (P.branch j).Q.H → (P.branch j).Q.ι → ((P.branch j).σ → ℂ) →ₗ[ℂ] ℂ
  twist : (P.fibre j).toHeightLimit.Twists (P.fibre j).m exponent
  parameters : (convexHull ℝ (P.branch j).regular ∈ 𝓝 (0 : (P.branch j).σ → ℂ)) ∨
    ∀ z ∈ (P.branch j).regular, ∀ᵐ h ∂(P.branch j).Q.μ, ((∑ w, exponent h w) z).re = 0

namespace HeightCuts

variable {P j ν} (A : P.HeightCuts j ν)

include A in
theorem dominated (f : L.Tests M) :
    Dominated (P.branch j) (P.branch j).bottom (move (P.branch j).bottom_eq f) (P.fibre j).m := by
  have hn : (P.branch j).Q.P.d (P.branch j).bottom (P.fibre j).m ≠ 0 :=
    (P.fibre j).coefficient ▸ one_ne_zero
  rcases A.parameters with h | h
  · exact A.twist.dominated _ _ hn h
  · exact A.twist.dominated_unitary _ _ hn h

theorem stable_tensor (q : P.OrbitalTensor j) :
    ∀ᵐ x ∂ν, evaluate (fun w => (P.fibre j).form (A.point x) w ((P.fibre j).m w)) q =
      P.stableForm j (A.cut x) q := by
  induction q using PiTensorProduct.induction_on with
  | smul_tprod a f =>
    filter_upwards [Filter.eventually_all.mpr (fun w => A.stable w (f w))] with x hx
    simp only [stableForm, map_smul, evaluate_pure, LinearMap.comp_apply, hx]
    rfl
  | add q r hq hr =>
    filter_upwards [hq,hr] with x hq' hr'
    rw [map_add, map_add, hq', hr']

theorem expansion (hz : ∀ v, (P.place v).Supported (j v)) (f : L.Tests M) :
    ∀ᵐ x ∂ν, (P.fibre j).density f (A.point x) =
      ∑ a : P.Labels, P.productEntry j a * P.column j (A.cut x) a (P.inducingTensor j f) := by
  filter_upwards [A.stable_tensor (P.inducingTensor j f)] with x hx
  refine hx.trans ?_
  rw [P.stable_expansion j hz]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

end HeightCuts

variable {Q : ∀ v : (L.atLevi M).V, Factors (PlaceGroupPoints F (B.group M).G v.val)}
    (R : Factors.Realization (D.measures M) Q)
    (hV : ∀ v, Sum.inl v ∈ (L.atLevi M).V)
    (dy : ∀ v, Measure (localKernel (L.atLevi M) v)) [∀ v, (dy v).IsHaarMeasure]
    (s : Base (L.atLevi M) → (L.atLevi M).Domain)
    [MeasurableSpace (Base (L.atLevi M))] {base : Measure (Base (L.atLevi M))}

/-- Only ordinary local traces enter this test of a proposed tuple row. -/
def OrdinaryColumn (A : P.HeightCuts j base) (a : P.Labels) (d : L.Rep M →₀ ℂ) : Prop :=
  ∀ (i : Factors.OuterIndex Q) (k : Factors.Index Q),
    let f := (R.level (Factors.forget i)).test (LevelKernel.middle R.level k)
    ∀ᵐ x ∂base, P.column j (A.cut x) a (P.inducingTensor j f) =
      R.scalarRow i (levi_reductive B M) hV dy s k x d

theorem delta_of_columns [SFinite base] (ho : ∀ v, OuterFamily (Q v).restricted)
    (hp : MeasurePreserving (fibres J dy s).point (base.prod (Measure.pi dy)) (D.measures M).dg)
    (A : P.HeightCuts j base) (hz : ∀ v, (P.place v).Supported (j v))
    (d : P.Labels → L.Rep M →₀ ℂ)
    (h : ∀ a, P.productEntry j a ≠ 0 → P.OrdinaryColumn j R hV dy s A a (d a)) :
    (P.branch j).T.delta = P.assemble d j := by
  apply P.identify_branch R ho hV dy s hp j
  intro i k
  let f := (R.level (Factors.forget i)).test (LevelKernel.middle R.level k)
  refine ⟨A.dominated f,A.point,A.measure,?_⟩
  have he (a : P.Labels) : ∀ᵐ x ∂base,
      P.productEntry j a * P.column j (A.cut x) a (P.inducingTensor j f) =
      P.productEntry j a * R.scalarRow i (levi_reductive B M) hV dy s k x (d a) := by
    by_cases ha : P.productEntry j a = 0
    · simp [ha]
    exact (h a ha i k).mono fun _ hx => congrArg (P.productEntry j a * ·) hx
  filter_upwards [A.expansion hz f, ae_all_iff.mpr he] with x hx he'
  refine hx.trans ?_
  simp only [assemble, map_sum, map_smul, smul_eq_mul, he']

variable {E : NumberField.InfinitePlace F → Type} [∀ w, Ring (E w)]
    [∀ w, Algebra ℝ (E w)] [∀ w, FiniteDimensional ℝ (E w)] [∀ w, TopologicalSpace (E w)]
    [∀ w, IsModuleTopology ℝ (E w)]

/-- Simultaneous identification on the ordinary mixed family. -/
theorem mixed_columns [BorelSpace (Base J)] (T : LevelModel (E := E) J)
    (hs : Measurable s) (hr : Function.RightInverse s (label J))
    (A : ∀ j : P.Choices, P.HeightCuts j (slicing J dy (D.measures M) (levi_reductive B M)).base)
    (hz : ∀ v j, (P.place v).Supported j) (d : P.Labels → L.Rep M →₀ ℂ)
    (h : ∀ j a, P.productEntry j a ≠ 0 → P.OrdinaryColumn j
      (T.realization (D.measures M) (B.group M).smooth (levi_reductive B M))
        T.allInfinite dy s (A j) a (d a)) :
    ∀ j : P.Choices, (P.branch j).T.delta = P.assemble d j := by
  let W := slicing J dy (D.measures M) (levi_reductive B M)
  exact fun j => P.delta_of_columns j _ T.allInfinite dy s (mixed_outer T.R T.U J)
    (W.preserving hs hr) (A j) (fun v => hz v (j v)) d (h j)

omit [MeasurableSpace (Base (L.atLevi M))] in
theorem recover_columns (d : P.Labels → L.Rep M →₀ ℂ)
    (h : ∀ j : P.Choices, (P.branch j).T.delta = P.assemble d j) (π : L.Rep M)
    (hd : d P.chosen = Finsupp.single π 1) :
    (∑ j : P.Choices, P.coefficient j • (P.branch j).T.delta) = Finsupp.single π 1 ∧
      ∀ f : L.Tests S.ambient, P.endoscopic f = invariantCharacter D M π f := by
  have he : ∑ j : P.Choices, P.coefficient j • (P.branch j).T.delta = Finsupp.single π 1 := by
    simp only [h, P.inverse_assemble, hd]
  refine ⟨he,fun f => ?_⟩
  have ht := congrArg (Finsupp.linearCombination ℂ (fun ρ => invariantCharacter D M ρ f)) he
  rw [map_sum, Finsupp.linearCombination_single, one_smul] at ht
  simp only [endoscopic, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    CompoundBranch.transferred_eq]
  simpa only [map_smul, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using ht

omit [MeasurableSpace (Base (L.atLevi M))] in
theorem vanish_columns (d : P.Labels → L.Rep M →₀ ℂ)
    (h : (P.branch j).T.delta = P.assemble d j)
    (hz : ∀ a, d a ≠ 0 → ∃ v, (P.place v).entry (j v) (a v) = 0) :
    (P.branch j).T.delta = 0 ∧ (P.branch j).transferred = 0 := by
  have he := h.trans (P.assemble_zero d j hz)
  refine ⟨he,LinearMap.ext fun f => ?_⟩
  simp [CompoundBranch.transferred_eq, he]

end Langlands.Stabilization.Ordinary.Spectral.FibreInversion

#check Langlands.Stabilization.Ordinary.Spectral.FibreInversion.OrdinaryColumn
