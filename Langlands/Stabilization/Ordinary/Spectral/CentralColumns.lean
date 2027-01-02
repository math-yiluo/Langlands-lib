import Langlands.Stabilization.Ordinary.Spectral.CentralTraces
import Langlands.Stabilization.Ordinary.Spectral.FullColumns

/-! Ordinary columns compared after summing over central shifts. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 7000

open Finset MeasureTheory Langlands.TraceFormula.Ordinary Langlands.Global Langlands.FiniteVectors
open scoped Classical CategoryTheory.MonObj CompactlySupported

namespace Langlands.Stabilization.Ordinary.Spectral.FibreInversion.HeightCuts

open KernelRank LocalHeightProduct CentralHeights
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  CentralDatum.Level.Measures.haar CentralDatum.Level.secondCountableDomain

universe l

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} {D : L.CharacterData.{0,l}} {M : S.Levi} {P : FibreInversion D M}
    {j : P.Choices} {Q : ∀ v : (L.atLevi M).V, Factors (PlaceGroupPoints F (B.group M).G v.val)}
    (R : Factors.Realization (D.measures M) Q)
    [MeasurableSpace (Shifts (L.atLevi M))] [MeasurableSpace (CentralHeights.Quotient (L.atLevi M))]
    {dy : ∀ v, Measure (localKernel (L.atLevi M) v)} [∀ v, (dy v).IsHaarMeasure]
    {dn : Measure (kernel (L.atLevi M))} [dn.IsHaarMeasure]
    (W : Stages (L.atLevi M) dy (D.measures M) dn) (A : P.HeightCuts j W.heights.base)

local notation "J" => L.atLevi M

/-- One may choose a compact lift separately at each outer height. The
inner comparison only concerns almost every shift for that particular lift. -/
def SplitColumn (a : P.Labels) (d : L.Rep M →₀ ℂ) : Prop :=
  ∀ (i : Factors.OuterIndex Q) (k : Factors.Index Q),
    let K := R.level (Factors.forget i)
    let b := LevelKernel.middle R.level k
    ∀ᵐ x ∂W.heights.base, ∃ f : C_c((L.atLevi M).Domain, ℂ),
      IsFiniteVector (left (Factors.subgroup Q)) (f : (L.atLevi M).Domain → ℂ) ∧
      CentralLift.project (D.measures M).dz (L.atLevi M).character f = (K.test b).val ∧
      ∃ z : Shifts J → ℂ,
        P.column j (A.cut x) a (P.inducingTensor j (K.test b)) = (∫ y, z y ∂W.shifts.base) ∧
        ∀ᵐ y ∂W.shifts.base, z y = ∑ π ∈ d.support, d π *
          fibreTrace J dy π f (W.heights.sectionAt x * (W.shifts.sectionAt y).val)

omit [MeasurableSpace (Shifts (L.atLevi M))] [MeasurableSpace (CentralHeights.Quotient (L.atLevi M))] in
theorem finite_outer (i : Factors.Index Q) (b : C_c((L.atLevi M).Domain, ℂ)) :
    IsFiniteVector (left (Factors.subgroup Q))
      (outerProduct (D.measures M) (R.level i).kernel b : (L.atLevi M).Domain → ℂ) := by
  have := (D.measures M).lc
  have hf : IsFiniteVector (left (Factors.subgroup Q)) ((R.level i).kernel : (L.atLevi M).Domain → ℂ) :=
    finite_product _ (Factors.subgroup Q) (fun v => (Q v).H)
      (fun v => (Factors.outer Q i v : PlaceGroupPoints F (B.group M).G v.val → ℂ))
      (fun k => k.property) (fun v => (Q v).finite (i v))
  exact triple_finite _ _ hf (D.measures M).dg b (UnitaryOrbit.involution _)

theorem profile_column (a : P.Labels) (d : L.Rep M →₀ ℂ) (h : A.SplitColumn R W a d)
    (i : Factors.OuterIndex Q) (k : Factors.Index Q) :
    let K := R.level (Factors.forget i)
    let b := LevelKernel.middle R.level k
    let t := outerProduct (D.measures M) K.kernel b
    ∀ᵐ x ∂W.heights.base, P.column j (A.cut x) a (P.inducingTensor j (K.test b)) =
      ∑ π ∈ d.support, d π * W.profile π t (W.heights.sectionAt x) := by
  let K := R.level (Factors.forget i)
  let b := LevelKernel.middle R.level k
  let t := outerProduct (D.measures M) K.kernel b
  have ht := finite_outer R (Factors.forget i) b
  filter_upwards [h i k] with x hx
  obtain ⟨f,hf,he,z,hz,hz'⟩ := hx
  let u (π : L.Rep M) (y) := d π * fibreTrace J dy π f
    (W.heights.sectionAt x * (W.shifts.sectionAt y).val)
  have hi (π : L.Rep M) : Integrable (u π) W.shifts.base :=
    ((W.represent R π f hf).1 _).const_mul _
  refine hz.trans ((integral_congr_ae hz').trans ?_)
  rw [integral_finsetSum _ (fun π _ => hi π)]
  apply sum_congr rfl
  intro π _
  rw [integral_const_mul, ← W.profile_eq R π W R f t hf ht he]
  rfl

theorem integrated_of_split (a : P.Labels) (d : L.Rep M →₀ ℂ) (h : A.SplitColumn R W a d)
    (i : Factors.OuterIndex Q) (k : Factors.Index Q) :
    A.IntegratedColumn a d ((R.level (Factors.forget i)).test (LevelKernel.middle R.level k)) := by
  let K := R.level (Factors.forget i)
  let b := LevelKernel.middle R.level k
  let t := outerProduct (D.measures M) K.kernel b
  let z (π : L.Rep M) (x) := d π * W.profile π t (W.heights.sectionAt x)
  have ht := finite_outer R (Factors.forget i) b
  have hi (π : L.Rep M) : Integrable (z π) W.heights.base := (W.integral R π t ht).1.const_mul _
  have he (π : L.Rep M) : (∫ x, z π x ∂W.heights.base) = d π * D.ordinary M π (K.test b) := by
    unfold z
    rw [integral_const_mul, (W.integral R π t ht).2]
    change _ = d π * CentralDatum.Level.ordinaryTrace (D.measures M) π (D.traceable M π) (K.test b)
    rw [CentralDatum.Level.ordinaryTrace_apply, K.projected]
  have hc : (fun x => P.column j (A.cut x) a (P.inducingTensor j (K.test b))) =ᵐ[W.heights.base]
      fun x => ∑ π ∈ d.support, z π x := A.profile_column R W a d h i k
  refine ⟨(integrable_finsetSum _ (fun π _ => hi π)).congr hc.symm,(integral_congr_ae hc).trans ?_⟩
  rw [integral_finsetSum _ (fun π _ => hi π)]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun π _ => he π

theorem identify_split (ho : ∀ v, OuterFamily (Q v).restricted)
    (hz : ∀ v, (P.place v).Supported (j v)) (d : P.Labels → L.Rep M →₀ ℂ)
    (h : ∀ a, P.productEntry j a ≠ 0 → A.SplitColumn R W a (d a)) :
    (P.branch j).T.delta = P.assemble d j :=
  A.identify R ho hz d fun a ha => A.integrated_of_split R W a (d a) (h a ha)

end Langlands.Stabilization.Ordinary.Spectral.FibreInversion.HeightCuts

#check Langlands.Stabilization.Ordinary.Spectral.FibreInversion.HeightCuts.SplitColumn
