import Langlands.Shimura.PEL.HarrisShelstadUnitaryChart
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerHaar
import Langlands.Shimura.PEL.HarrisKottwitzTraceDensityTransport
import Langlands.BaseChange.TwistedOrbitalEquiv
import Langlands.TraceFormula.OpenSubgroupOrbitalIntegral
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Shimura.PEL.HarrisNormOneCoefficientTransfer
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.Shimura.PEL.HarrisKottwitzOrbitalConjugacy
import Langlands.Shimura.PEL.HarrisKottwitzStableInvariants

/-!
# Orbits of the Harris group and of the product of unitary groups

For a point `δ` of the multiplier-one subgroup `U` of the norm-one slice `G₁`, the Harris orbit
measures at `δ` (a Haar measure of trace density `c` on the centralizer `G_{1,δ}` and a
compatible measure on `G_{1,δ} \ G₁`) give orbit measures of the same density at the image of
`δ` in `∏_τ U(p_τ, n - p_τ)`: restrict the centralizer measure to `U_δ = G_{1,δ} ∩ U`, choose a
compatible measure on `U_δ \ U`, and transport both by the chart.
-/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Filter Set
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical ContDiff Topology TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open Langlands.RealReductive

universe u v w

section Density

variable {E : Type u} [Field E] [NumberField E] {n : ℕ}

local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)

/-- The trace density of the Harris group is the trace density of the product of unitary
groups indexed by the real places. -/
theorem hasTraceDensity_iff_unitary {H : Type*} [MeasurableSpace H] (μ : Measure H)
    (mat : H → M) (V : Submodule ℝ M) (c : ℝ) :
    KottwitzReal.HasTraceDensity μ mat V c ↔
      Langlands.RealReductive.HasTraceDensity (E →+* ℝ) n μ mat V c :=
  Iff.rfl

/-- A trace density passes to the restriction of the measure along a measurable embedding
whose range contains every point with matrices in the exponential of `V`. -/
theorem HasTraceDensity.comap_of_forall_mem_range {H H' : Type*} [MeasurableSpace H]
    [MeasurableSpace H'] {μ : Measure H} {mat : H → M} {V : Submodule ℝ M} {c : ℝ}
    (hμ : HasTraceDensity μ mat V c) {j : H' → H} (hj : MeasurableEmbedding j)
    (hrange : ∀ h : H, ∀ X : V, mat h = NormedSpace.exp (X : M) → h ∈ range j) :
    HasTraceDensity (μ.comap j) (mat ∘ j) V c := by
  intro b
  refine (hμ b).congr' (Eventually.of_forall fun ε => ?_)
  have hS : (μ.comap j) ((mat ∘ j) ⁻¹' ((fun X : V => NormedSpace.exp (X : M)) ''
      {X | ∀ i, |b.repr X i| < ε})) = μ (mat ⁻¹' ((fun X : V => NormedSpace.exp (X : M)) ''
      {X | ∀ i, |b.repr X i| < ε})) := by
    rw [hj.comap_apply, preimage_comp, image_preimage_eq_inter_range, inter_eq_left.mpr]
    rintro h ⟨X, -, hX⟩
    exact hrange h X hX.symm
  simp only [hS]

/-- A trace density passes to the image of the measure under a measurable equivalence that
preserves the matrices. -/
theorem HasTraceDensity.map_measurableEquiv {H H' : Type*} [MeasurableSpace H]
    [MeasurableSpace H'] {μ : Measure H} {mat : H → M} {V : Submodule ℝ M} {c : ℝ}
    (hμ : HasTraceDensity μ mat V c) (e : H ≃ᵐ H') {mat' : H' → M}
    (hmat : ∀ x, mat' (e x) = mat x) :
    HasTraceDensity (μ.map e) mat' V c := by
  intro b
  refine (hμ b).congr' (Eventually.of_forall fun ε => ?_)
  have hpre : e ⁻¹' (mat' ⁻¹' ((fun X : V => NormedSpace.exp (X : M)) ''
      {X | ∀ i, |b.repr X i| < ε})) = mat ⁻¹' ((fun X : V => NormedSpace.exp (X : M)) ''
      {X | ∀ i, |b.repr X i| < ε}) := by
    ext x
    simp only [mem_preimage, hmat]
  simp only [e.map_apply, hpre]

/-- The exponential of a skew element is unitary for the archimedean Harris involution. -/
theorem exp_mul_harrisArchimedeanInvolution_exp {I : Type*} [Fintype I] [DecidableEq I]
    (d : I) (X : I → Matrix (Fin n) (Fin n) ℂ) (hX : harrisArchimedeanInvolution n I d X = -X) :
    NormedSpace.exp X * harrisArchimedeanInvolution n I d (NormedSpace.exp X) = 1 := by
  have h1 : harrisArchimedeanInvolution n I d (NormedSpace.exp X) = NormedSpace.exp (-X) := by
    rw [← hX]
    exact AlgebraInvolution.apply_exp _ X
  have h2 := (NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl X))).symm
  rw [add_neg_cancel, NormedSpace.exp_zero] at h2
  rw [h1]
  exact h2

end Density

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "I" => (E →+* ℝ)
local notation "U" => normOneUnitary σ
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
local notation "s" => harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished
local notation "p" => harrisSignature n C.distinguished
/-- The Harris chart with the product unitary group as its codomain. -/
private def normOneUnitaryChart : U ≃ₜ* productUnitaryGroup I n p :=
  D.harrisNormOneGroupChart C

local notation "unitaryChart" => normOneUnitaryChart D C

/-- A point whose matrices are the exponential of a skew matrix has multiplier one. -/
theorem multiplier_eq_one_of_pointMatrices_eq_exp {g : G} {X : M} (hX : s X = -X)
    (hg : pointMatrices D C g = NormedSpace.exp X) : multiplier σ g = 1 := by
  have hν : algebraMap ℝ M (multiplier σ g : ℝ) = algebraMap ℝ M 1 := by
    rw [← pointMatrices_similitude D C g, hg, exp_mul_harrisArchimedeanInvolution_exp C.distinguished X hX, map_one]
  let i : Fin n := ⟨0, Nat.zero_lt_of_lt D.rank_gt_one⟩
  have hentry := congrArg (fun m : M => m C.distinguished i i) hν
  apply Units.ext
  simpa [Matrix.algebraMap_matrix_apply] using hentry

section Conjugation

omit [IsScalarTower E F A] in
theorem conj_mem_normOneUnitary (g : G₁) {v : G₁} (hv : v ∈ U) : g⁻¹ * v * g ∈ U := by
  change normOneMultiplier σ (g⁻¹ * v * g) = 1
  have hv' : normOneMultiplier σ v = 1 := hv
  rw [map_mul, map_mul, map_inv, hv', mul_one, inv_mul_cancel]

omit [IsScalarTower E F A] in
theorem conj_inv_mem_normOneUnitary (g : G₁) {v : G₁} (hv : v ∈ U) : g * v * g⁻¹ ∈ U := by
  have h := conj_mem_normOneUnitary D g⁻¹ hv
  rwa [inv_inv] at h

/-- Conjugation `v ↦ g⁻¹ v g` by a point `g` of `G₁`, an automorphism of the normal subgroup
`U`. -/
def unitaryConj [Module.Finite ℚ A] (g : G₁) : U ≃ₜ* U :=
  { toFun := fun v => ⟨g⁻¹ * v * g, conj_mem_normOneUnitary D g v.property⟩
    invFun := fun v => ⟨g * v * g⁻¹, conj_inv_mem_normOneUnitary D g v.property⟩
    left_inv := fun v => Subtype.ext (show g * (g⁻¹ * (v : G₁) * g) * g⁻¹ = v by group)
    right_inv := fun v => Subtype.ext (show g⁻¹ * (g * (v : G₁) * g⁻¹) * g = v by group)
    map_mul' := fun v w => Subtype.ext
      (show g⁻¹ * ((v : G₁) * w) * g = (g⁻¹ * v * g) * (g⁻¹ * w * g) by group)
    continuous_toFun :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
    continuous_invFun :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _ }

omit [IsScalarTower E F A] in
@[simp] theorem unitaryConj_apply_coe [Module.Finite ℚ A] (g : G₁) (v : U) :
    ((unitaryConj D g v : U) : G₁) = g⁻¹ * v * g := rfl

omit [IsScalarTower E F A] in
theorem mem_normOneUnitary_iff {x : G₁} : x ∈ U ↔ (normOneMultiplier σ x : ℝ) = 1 := by
  change normOneMultiplier σ x = 1 ↔ _
  exact ⟨fun h => Units.val_eq_one.mpr h, fun h => Units.val_eq_one.mp h⟩

omit [IsScalarTower E F A] in
/-- `U` has index at most two in `G₁`: the product of two points outside `U` lies in `U`. -/
theorem mul_mem_normOneUnitary_of_not_mem {x y : G₁} (hx : x ∉ U) (hy : y ∉ U) : x * y ∈ U := by
  rw [mem_normOneUnitary_iff] at hx hy ⊢
  have hx' := (normOneMultiplier_eq_one_or_neg_one σ x).resolve_left hx
  have hy' := (normOneMultiplier_eq_one_or_neg_one σ y).resolve_left hy
  rw [map_mul, Units.val_mul, hx', hy']
  norm_num

omit [IsScalarTower E F A] in
theorem mul_inv_mem_normOneUnitary_of_not_mem {x y : G₁} (hx : x ∉ U) (hy : y ∉ U) :
    x * y⁻¹ ∈ U :=
  mul_mem_normOneUnitary_of_not_mem D hx (by rwa [Subgroup.inv_mem_iff])

omit [IsScalarTower E F A] in
theorem inv_mul_mem_normOneUnitary_of_not_mem {x y : G₁} (hx : x ∉ U) (hy : y ∉ U) :
    x⁻¹ * y ∈ U :=
  mul_mem_normOneUnitary_of_not_mem D (by rwa [Subgroup.inv_mem_iff]) hy

end Conjugation

section Orbits

variable [Module.Finite ℚ A]

private local instance : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
private local instance : T2Space G₁ := t2Space_normOne σ
private local instance : SecondCountableTopology G₁ := secondCountableTopology_normOne σ

private local instance (g : G₁) : MeasurableSpace (twistedCentralizer (MonoidHom.id G₁) g) := borel _
private local instance (g : G₁) : BorelSpace (twistedCentralizer (MonoidHom.id G₁) g) := ⟨rfl⟩
private local instance (g : G₁) :
    MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G₁) g)) := borel _
private local instance (g : G₁) :
    BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G₁) g)) := ⟨rfl⟩
private local instance (u : U) : MeasurableSpace (twistedCentralizer (MonoidHom.id U) u) := borel _
private local instance (u : U) : BorelSpace (twistedCentralizer (MonoidHom.id U) u) := ⟨rfl⟩
private local instance (u : U) :
    MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id U) u)) := borel _
private local instance (u : U) :
    BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id U) u)) := ⟨rfl⟩

/-- The restriction of a Haar measure of the norm-one slice to the open subgroup `U`. -/
abbrev unitaryRestriction (μ : Measure G₁) : Measure U := μ.comap (Subtype.val : U → G₁)

omit [IsScalarTower E F A] in
theorem isHaarMeasure_unitaryRestriction (μ : Measure G₁) [IsHaarMeasure μ] :
    IsHaarMeasure (unitaryRestriction D μ) :=
  IsHaarMeasure.comap (mH := inferInstance) μ (f := (normOneUnitary σ).subtype)
    (isOpen_normOneUnitary σ).isOpenEmbedding_subtypeVal

include C in
theorem isMulRightInvariant_unitaryRestriction (μ : Measure G₁) [IsHaarMeasure μ] :
    IsMulRightInvariant (unitaryRestriction D μ) := by
  have := isMulRightInvariant_normOne D C μ
  exact IsMulRightInvariant.comap μ (f := (normOneUnitary σ).subtype)
    (isOpen_normOneUnitary σ).isOpenEmbedding_subtypeVal.measurableEmbedding

/-- The Haar measure on `∏_τ U(p_τ, n - p_τ)` obtained by restricting a Haar measure of the
norm-one slice to `U` and transporting it by the chart. -/
def unitaryAmbientMeasure (μ : Measure G₁) : Measure (productUnitaryGroup I n p) :=
  (unitaryRestriction D μ).map unitaryChart

theorem isHaarMeasure_unitaryAmbientMeasure (μ : Measure G₁) [IsHaarMeasure μ] :
    IsHaarMeasure (unitaryAmbientMeasure D C μ) := by
  have := isHaarMeasure_unitaryRestriction D μ
  exact ContinuousMulEquiv.isHaarMeasure_map _ unitaryChart

theorem isMulRightInvariant_unitaryAmbientMeasure (μ : Measure G₁) [IsHaarMeasure μ] :
    IsMulRightInvariant (unitaryAmbientMeasure D C μ) := by
  have := isMulRightInvariant_unitaryRestriction D C μ
  exact isMulRightInvariant_map unitaryChart _

/-- The chart on the centralizer of a point of `U`. -/
def unitaryCentralizerEquiv (δ : U) :
    twistedCentralizer (MonoidHom.id U) δ ≃ₜ*
      pointCentralizer I n p (unitaryChart δ) :=
  Langlands.BaseChange.twistedCentralizerEquiv unitaryChart (MonoidHom.id _)
    (MonoidHom.id _) (fun _ => rfl) δ

/-- The chart on the orbit of a point of `U`. -/
def unitaryOrbitQuotientEquiv (δ : U) :
    LeftQuotient (twistedCentralizer (MonoidHom.id U) δ) ≃ₜ
      LeftQuotient (pointCentralizer I n p (unitaryChart δ)) :=
  Langlands.BaseChange.twistedOrbitQuotientEquiv unitaryChart (MonoidHom.id _)
    (MonoidHom.id _) (fun _ => rfl) δ

omit [Module.Finite ℚ A] in
/-- The skew centralizer of a point of `U` is the centralizer Lie algebra of its image. -/
theorem eq_centralizerLie {δ : U} {V : Submodule ℝ M}
    (hV : ∀ X, X ∈ V ↔ s X = -X ∧ Commute X (pointMatrices D C δ.val.val)) :
    V = centralizerLie I n p (unitaryMatrices I n p (unitaryChart δ)) := by
  ext X
  have hmat : unitaryMatrices I n p (unitaryChart δ) = pointMatrices D C δ.val.val :=
    unitaryMatrices_harrisUnitaryChart D C δ
  rw [hV, hmat]
  change _ ↔ X + s X = 0 ∧ X ∈ Subalgebra.centralizer ℝ {pointMatrices D C δ.val.val}
  rw [Subalgebra.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  refine and_congr ?_ ⟨fun h => h.eq.symm, fun h => h.symm⟩
  rw [add_eq_zero_iff_eq_neg']

/-- The restriction to `U` of a centralizer measure at a point `δ` of `U`. -/
abbrev unitaryCentralizerRestriction (δ : U)
    (μH : Measure (twistedCentralizer (MonoidHom.id G₁) (δ : G₁))) :
    Measure (twistedCentralizer (MonoidHom.id U) δ) :=
  μH.comap (centralizerInclusion U δ)

instance isHaarMeasure_unitaryCentralizerRestriction (δ : U)
    (μH : Measure (twistedCentralizer (MonoidHom.id G₁) (δ : G₁))) [IsHaarMeasure μH] :
    IsHaarMeasure (unitaryCentralizerRestriction D δ μH) :=
  IsHaarMeasure.comap (mH := inferInstance) μH (f := centralizerInclusion U δ)
    (isOpenEmbedding_centralizerInclusion U δ (isOpen_normOneUnitary σ))

instance isMulRightInvariant_unitaryCentralizerRestriction (δ : U)
    (μH : Measure (twistedCentralizer (MonoidHom.id G₁) (δ : G₁))) [IsMulRightInvariant μH] :
    IsMulRightInvariant (unitaryCentralizerRestriction D δ μH) :=
  IsMulRightInvariant.comap μH (f := centralizerInclusion U δ)
    (measurableEmbedding_centralizerInclusion U δ (isOpen_normOneUnitary σ))

/-- The centralizer measure at the image of `δ` in `∏_τ U(p_τ, n - p_τ)`. -/
def unitaryCentralizerMeasure (δ : U)
    (μH : Measure (twistedCentralizer (MonoidHom.id G₁) (δ : G₁))) :
    Measure (pointCentralizer I n p (unitaryChart δ)) :=
  (unitaryCentralizerRestriction D δ μH).map (unitaryCentralizerEquiv D C δ)

omit [Module.Finite ℚ A] in
/-- The restriction to `U_δ` of a centralizer measure on `G₁` keeps its trace density: every
exponential of a skew element has multiplier one, so the exponential boxes lie in `U`. -/
theorem hasTraceDensity_unitaryCentralizerRestriction (δ : U)
    {μH : Measure (twistedCentralizer (MonoidHom.id G₁) (δ : G₁))} {V : Submodule ℝ M}
    (hV : ∀ X, X ∈ V ↔ s X = -X ∧ Commute X (pointMatrices D C δ.val.val)) {c : ℝ}
    (hμH : KottwitzReal.HasTraceDensity μH (fun h => pointMatrices D C h.val.val) V c) :
    KottwitzReal.HasTraceDensity (unitaryCentralizerRestriction D δ μH)
      (fun h => pointMatrices D C h.val.val.val) V c := by
  have hrange : ∀ (h : twistedCentralizer (MonoidHom.id G₁) (δ : G₁)) (X : V),
      pointMatrices D C h.val.val = NormedSpace.exp (X : M) →
        h ∈ Set.range (centralizerInclusion U δ) := by
    intro h X hX
    have hmult := multiplier_eq_one_of_pointMatrices_eq_exp D C ((hV X).1 X.2).1 hX
    exact MonoidHom.mem_range.mp
      ((mem_range_centralizerInclusion U δ h).mpr (MonoidHom.mem_ker.mpr hmult))
  exact hμH.comap_of_forall_mem_range
    (measurableEmbedding_centralizerInclusion U δ (isOpen_normOneUnitary σ)) hrange

omit [Module.Finite ℚ A] in
/-- The centralizer measure at the image of `δ` has the trace density of the centralizer
measure on `G₁`. -/
theorem hasTraceDensity_unitaryCentralizerMeasure (δ : U)
    {μH : Measure (twistedCentralizer (MonoidHom.id G₁) (δ : G₁))} {V : Submodule ℝ M}
    (hV : ∀ X, X ∈ V ↔ s X = -X ∧ Commute X (pointMatrices D C δ.val.val)) {c : ℝ}
    (hμH : KottwitzReal.HasTraceDensity μH (fun h => pointMatrices D C h.val.val) V c) :
    Langlands.RealReductive.HasTraceDensity I n (unitaryCentralizerMeasure D C δ μH)
      (fun h => unitaryMatrices I n p h.1)
      (centralizerLie I n p (unitaryMatrices I n p (unitaryChart δ))) c := by
  rw [← eq_centralizerLie D C hV, ← hasTraceDensity_iff_unitary]
  exact (hasTraceDensity_unitaryCentralizerRestriction D C δ hV hμH).map_measurableEquiv
    (unitaryCentralizerEquiv D C δ).toHomeomorph.toMeasurableEquiv
    (mat' := fun h => unitaryMatrices I n p h.1) (fun _ => rfl)

/-- Construct orbit measures at the image of `δ ∈ U` from a two-sided centralizer Haar
measure of trace density `c` in `G₁`. Restrict it to `U_δ`, choose a compatible measure on
`U_δ \ U`, and transport both by the chart. -/
theorem exists_unitaryOrbitMeasures (μ : Measure G₁) [IsHaarMeasure μ] (δ : U)
    (μH : Measure (twistedCentralizer (MonoidHom.id G₁) (δ : G₁))) [IsHaarMeasure μH]
    [IsMulRightInvariant μH] {V : Submodule ℝ M}
    (hV : ∀ X, X ∈ V ↔ s X = -X ∧ Commute X (pointMatrices D C δ.val.val)) {c : ℝ}
    (hμH : KottwitzReal.HasTraceDensity μH (fun h => pointMatrices D C h.val.val) V c) :
    ∃ νU : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id U) δ)),
      IsCompatible (twistedCentralizer (MonoidHom.id U) δ) (unitaryRestriction D μ)
        (unitaryCentralizerRestriction D δ μH) νU ∧
      ∃ N : OrbitMeasures I n p (unitaryAmbientMeasure D C μ) (unitaryChart δ) c,
        N.centralizer = unitaryCentralizerMeasure D C δ μH ∧
        N.quotient = νU.map (unitaryOrbitQuotientEquiv D C δ) := by
  have : LocallyCompactSpace U :=
    (isOpen_normOneUnitary σ).isOpenEmbedding_subtypeVal.locallyCompactSpace
  have := isHaarMeasure_unitaryRestriction D μ
  have := isMulRightInvariant_unitaryRestriction D C μ
  have hHU : IsClosed ((twistedCentralizer (MonoidHom.id U) δ : Subgroup U) : Set U) :=
    isClosed_centralizer_id δ
  have : LocallyCompactSpace (twistedCentralizer (MonoidHom.id U) δ) :=
    hHU.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : T2Space U := inferInstance
  have : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology (twistedCentralizer (MonoidHom.id U) δ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : BorelSpace U := inferInstance
  have : (unitaryRestriction D μ).Regular := regular_of_isFiniteMeasureOnCompacts _
  have : (unitaryCentralizerRestriction D δ μH).Regular := regular_of_isFiniteMeasureOnCompacts _
  obtain ⟨νU, hνU⟩ := compatibleMeasureExists (twistedCentralizer (MonoidHom.id U) δ) hHU
    (unitaryRestriction D μ) (unitaryCentralizerRestriction D δ μH)
  refine ⟨νU, hνU, ?_⟩
  have hc := isCompatible_map_equiv unitaryChart
    (twistedCentralizer (MonoidHom.id U) δ) (pointCentralizer I n p (unitaryChart δ))
    (unitaryCentralizerEquiv D C δ) (fun _ => rfl) (unitaryOrbitQuotientEquiv D C δ)
    (fun _ => rfl) (unitaryRestriction D μ) (unitaryCentralizerRestriction D δ μH) νU hνU
  have hH : IsHaarMeasure (unitaryCentralizerMeasure D C δ μH) :=
    ContinuousMulEquiv.isHaarMeasure_map _ (unitaryCentralizerEquiv D C δ)
  have hR : IsMulRightInvariant (unitaryCentralizerMeasure D C δ μH) :=
    isMulRightInvariant_map (unitaryCentralizerEquiv D C δ) _
  exact ⟨{ centralizer := unitaryCentralizerMeasure D C δ μH
           density := hasTraceDensity_unitaryCentralizerMeasure D C δ hV hμH
           quotient := νU.map (unitaryOrbitQuotientEquiv D C δ)
           compatible := hc }, rfl, rfl⟩

omit [Module.Finite ℚ A] in
/-- Orbital integrals at the image of `δ` are orbital integrals on `U` of the pulled-back
function, for the transported quotient measure. -/
theorem orbitalIntegral_unitaryOrbitQuotientEquiv (δ : U)
    (νU : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id U) δ)))
    (φ : productUnitaryGroup I n p → ℂ) :
    (Integrable (twistedOrbitFunction (MonoidHom.id _) (unitaryChart δ) φ)
        (νU.map (unitaryOrbitQuotientEquiv D C δ)) ↔
      Integrable (twistedOrbitFunction (MonoidHom.id U) δ (φ ∘ unitaryChart)) νU) ∧
    orbitalIntegral (unitaryChart δ) (νU.map (unitaryOrbitQuotientEquiv D C δ)) φ =
      orbitalIntegral δ νU (φ ∘ unitaryChart) :=
  Langlands.BaseChange.integrable_and_twistedOrbitalIntegral_map_equiv unitaryChart
    (MonoidHom.id _) (MonoidHom.id _) (fun _ => rfl) δ νU φ

include C in
/-- The restriction of a Haar measure of `G₁` to `U` is invariant under conjugation by `G₁`,
since `G₁` is unimodular. -/
theorem map_unitaryConj_unitaryRestriction (μ : Measure G₁) [IsHaarMeasure μ] (g : G₁) :
    (unitaryRestriction D μ).map (unitaryConj D g) = unitaryRestriction D μ := by
  have hR := isMulRightInvariant_normOne D C μ
  have hmp : MeasurePreserving (fun x : G₁ => g⁻¹ * x * g) μ μ :=
    (measurePreserving_mul_right μ g).comp (measurePreserving_mul_left μ g⁻¹)
  have hemb : MeasurableEmbedding (Subtype.val : U → G₁) :=
    MeasurableEmbedding.subtype_coe (isOpen_normOneUnitary σ).measurableSet
  ext S hS
  rw [Measure.map_apply (map_continuous (unitaryConj D g)).measurable hS, hemb.comap_apply,
    hemb.comap_apply]
  have himg : Subtype.val '' (unitaryConj D g ⁻¹' S) =
      (fun x : G₁ => g⁻¹ * x * g) ⁻¹' (Subtype.val '' S) := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨unitaryConj D g v, hv, rfl⟩
    · rintro ⟨w, hw, hwx⟩
      have hx : x ∈ U := by
        have h := conj_mem_normOneUnitary D g⁻¹ w.property
        rw [hwx, inv_inv] at h
        simpa [mul_assoc] using h
      have hw' : unitaryConj D g ⟨x, hx⟩ = w := Subtype.ext hwx.symm
      exact ⟨⟨x, hx⟩, by rw [Set.mem_preimage, hw']; exact hw, rfl⟩
  rw [himg, hmp.measure_preimage (hemb.measurableSet_image.mpr hS).nullMeasurableSet]

/-- At a semisimple point of `U`, two-sided centralizer Haar measures of the same positive
trace density coincide. The compatible quotient measures for the same ambient measure coincide. -/
theorem unitaryOrbitMeasures_unique (μ : Measure G₁) [IsHaarMeasure μ] (u : U)
    (hu : IsSemisimple D C u.val.val) {c : ℝ} (hc : 0 < c)
    {η η' : Measure (twistedCentralizer (MonoidHom.id U) u)} [IsHaarMeasure η]
    [IsHaarMeasure η'] [IsMulRightInvariant η] [IsMulRightInvariant η']
    (hη : KottwitzReal.HasTraceDensity η (fun h => pointMatrices D C h.val.val.val)
      (skewCommutant s (pointMatrices D C u.val.val)) c)
    (hη' : KottwitzReal.HasTraceDensity η' (fun h => pointMatrices D C h.val.val.val)
      (skewCommutant s (pointMatrices D C u.val.val)) c)
    {ν ν' : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id U) u))}
    (hν : IsCompatible _ (unitaryRestriction D μ) η ν)
    (hν' : IsCompatible _ (unitaryRestriction D μ) η' ν') :
    η = η' ∧ ν = ν' := by
  have : LocallyCompactSpace U :=
    (isOpen_normOneUnitary σ).isOpenEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology _
  have hHU : IsClosed ((twistedCentralizer (MonoidHom.id U) u : Subgroup U) : Set U) :=
    isClosed_centralizer_id u
  have : LocallyCompactSpace (twistedCentralizer (MonoidHom.id U) u) :=
    hHU.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (twistedCentralizer (MonoidHom.id U) u) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have hB := productMatrixTraceForm_nondegenerate_skewCommutant p
    (pointMatrixUnit D C u.val.val) (multiplier σ u.val.val) hu
    (pointMatrices_similitude D C u.val.val)
  have he : η = η' := eq_of_hasTraceDensity hB hc hη hη'
  subst he
  exact ⟨rfl, IsCompatible.unique hHU hν hν'⟩

/-- At a semisimple `u ∈ U` and its conjugate `g⁻¹ u g` for `g ∈ G₁`, use two-sided
centralizer Haar measures of the same positive trace density and quotient measures compatible
with the same restricted ambient Haar measure. The orbital integral of `F` at `g⁻¹ u g`
equals the orbital integral of `v ↦ F (g⁻¹ v g)` at `u`, with equivalent integrability. -/
theorem unitaryOrbitalValues_conj (μ : Measure G₁) [IsHaarMeasure μ] (g : G₁) (u : U)
    (hu : IsSemisimple D C u.val.val) {c : ℝ} (hc : 0 < c)
    (η : Measure (twistedCentralizer (MonoidHom.id U) u)) [IsHaarMeasure η]
    [IsMulRightInvariant η]
    (hη : KottwitzReal.HasTraceDensity η (fun h => pointMatrices D C h.val.val.val)
      (skewCommutant s (pointMatrices D C u.val.val)) c)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id U) u)))
    (hν : IsCompatible _ (unitaryRestriction D μ) η ν)
    (η' : Measure (twistedCentralizer (MonoidHom.id U) (unitaryConj D g u))) [IsHaarMeasure η']
    [IsMulRightInvariant η']
    (hη' : KottwitzReal.HasTraceDensity η' (fun h => pointMatrices D C h.val.val.val)
      (skewCommutant s (pointMatrices D C (unitaryConj D g u).val.val)) c)
    (ν' : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id U) (unitaryConj D g u))))
    (hν' : IsCompatible _ (unitaryRestriction D μ) η' ν') (F : U → ℂ) :
    (Integrable (twistedOrbitFunction (MonoidHom.id U) (unitaryConj D g u) F) ν' ↔
      Integrable (twistedOrbitFunction (MonoidHom.id U) u (F ∘ unitaryConj D g)) ν) ∧
    orbitalIntegral (unitaryConj D g u) ν' F = orbitalIntegral u ν (F ∘ unitaryConj D g) := by
  have := isMulRightInvariant_unitaryRestriction D C μ
  have := isHaarMeasure_unitaryRestriction D μ
  let α := unitaryConj D g
  let eH := Langlands.BaseChange.twistedCentralizerEquiv α (MonoidHom.id U) (MonoidHom.id U)
    (fun _ => rfl) u
  let eQ := Langlands.BaseChange.twistedOrbitQuotientEquiv α (MonoidHom.id U)
    (MonoidHom.id U) (fun _ => rfl) u
  have hc' := isCompatible_map_equiv α (twistedCentralizer (MonoidHom.id U) u)
    (twistedCentralizer (MonoidHom.id U) (α u)) eH (fun _ => rfl) eQ (fun _ => rfl)
    (unitaryRestriction D μ) η ν hν
  rw [map_unitaryConj_unitaryRestriction D C μ g] at hc'
  let e := unitsConjAlgEquiv (pointMatrixUnit D C g.val)
  have hpres (X Y : M) : productMatrixTraceForm (e X) (e Y) = productMatrixTraceForm X Y := by
    simpa only [e, unitsConjAlgEquiv_apply, inv_inv] using
      productMatrixTraceForm_units_conj (pointMatrixUnit D C g.val)⁻¹ X Y
  have hηmap : KottwitzReal.HasTraceDensity (η.map eH)
      (fun h => pointMatrices D C h.val.val.val)
      (skewCommutant s (pointMatrices D C (α u).val.val)) c :=
    HasTraceDensity.map_of_algEquiv eH.toHomeomorph e
      (map_skewCommutant_pointMatrices_conj D C g.val u.val.val)
      (fun h => pointMatrices_conj D C g.val h.val.val.val) hpres hη
  have : IsHaarMeasure (η.map eH) := ContinuousMulEquiv.isHaarMeasure_map _ eH
  have : IsMulRightInvariant (η.map eH) := isMulRightInvariant_map eH η
  have hconj : IsConj u.val.val (α u).val.val := isConj_iff.mpr ⟨(g : G)⁻¹, by rw [inv_inv]; rfl⟩
  have hu' : IsSemisimple D C (α u).val.val :=
    isSemisimple_of_isStablyConjugate D C (isStablyConjugate_of_isConj D hconj) hu
  obtain ⟨-, h2⟩ := unitaryOrbitMeasures_unique D C μ (α u) hu' hc hηmap hη' hc' hν'
  subst h2
  exact Langlands.BaseChange.integrable_and_twistedOrbitalIntegral_map_equiv α (MonoidHom.id U)
    (MonoidHom.id U) (fun _ => rfl) u ν F

omit [IsScalarTower E F A] in
/-- For a quotient measure compatible with a right-invariant centralizer measure,
right translation preserves the quotient measure. Conjugation by a point of `U` therefore
preserves orbital integrals on `U` and integrability of the orbit function. -/
theorem orbitalValues_comp_unitaryConj_of_mem (μ : Measure G₁) (u : U)
    {η : Measure (twistedCentralizer (MonoidHom.id U) u)} [IsMulRightInvariant η]
    {ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id U) u))}
    (hν : IsCompatible _ (unitaryRestriction D μ) η ν) (x : U) (F : U → ℂ) :
    (Integrable (twistedOrbitFunction (MonoidHom.id U) u (F ∘ unitaryConj D (x : G₁))) ν ↔
      Integrable (twistedOrbitFunction (MonoidHom.id U) u F) ν) ∧
    orbitalIntegral u ν (F ∘ unitaryConj D (x : G₁)) = orbitalIntegral u ν F := by
  let r := rightTranslate (twistedCentralizer (MonoidHom.id U) u) x
  have hr : MeasurePreserving r.toMeasurableEquiv ν ν := hν.right_invariant x
  have hfun : twistedOrbitFunction (MonoidHom.id U) u (F ∘ unitaryConj D (x : G₁)) =
      twistedOrbitFunction (MonoidHom.id U) u F ∘ r.toMeasurableEquiv := by
    funext q
    induction q using Quotient.inductionOn with
    | h y =>
      change F (unitaryConj D (x : G₁) (y⁻¹ * u * y)) = F ((y * x)⁻¹ * u * (y * x))
      congr 1
      apply Subtype.ext
      change (x : G₁)⁻¹ * ((y⁻¹ * u * y : U) : G₁) * x = (((y * x)⁻¹ * u * (y * x) : U) : G₁)
      push_cast
      group
  refine ⟨by rw [hfun]; exact hr.integrable_comp_emb r.toMeasurableEquiv.measurableEmbedding, ?_⟩
  change (∫ q, twistedOrbitFunction (MonoidHom.id U) u (F ∘ unitaryConj D (x : G₁)) q ∂ν) =
    ∫ q, twistedOrbitFunction (MonoidHom.id U) u F q ∂ν
  rw [hfun]
  exact hr.integral_comp' _

/-- `unitaryOrbitalValues_conj` for a point given as a conjugate of the semisimple point `u`. -/
theorem orbitalIntegral_eq_of_unitaryConj_eq (μ : Measure G₁) [IsHaarMeasure μ] (g : G₁) (u : U)
    (hu : IsSemisimple D C u.val.val) {c : ℝ} (hc : 0 < c)
    (η : Measure (twistedCentralizer (MonoidHom.id U) u)) [IsHaarMeasure η]
    [IsMulRightInvariant η]
    (hη : KottwitzReal.HasTraceDensity η (fun h => pointMatrices D C h.val.val.val)
      (skewCommutant s (pointMatrices D C u.val.val)) c)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id U) u)))
    (hν : IsCompatible _ (unitaryRestriction D μ) η ν) {w : U} (hw : unitaryConj D g u = w)
    (η' : Measure (twistedCentralizer (MonoidHom.id U) w)) [IsHaarMeasure η']
    [IsMulRightInvariant η']
    (hη' : KottwitzReal.HasTraceDensity η' (fun h => pointMatrices D C h.val.val.val)
      (skewCommutant s (pointMatrices D C w.val.val)) c)
    (ν' : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id U) w)))
    (hν' : IsCompatible _ (unitaryRestriction D μ) η' ν') (F : U → ℂ) :
    orbitalIntegral w ν' F = orbitalIntegral u ν (fun v => F (unitaryConj D g v)) := by
  subst hw
  exact (unitaryOrbitalValues_conj D C μ g u hu hc η hη ν hν η' hη' ν' hν' F).2

/-- Let `u ∈ U` be semisimple with a two-sided centralizer Haar measure of positive trace
density `c` and a quotient measure compatible with the Haar measure on `G₁`. Use the same
trace density and the restricted ambient Haar measure for the orbit measures on `U`. For an
integrable orbit function at `u`, the sum of orbital integrals over the `U`-classes in the
`G₁`-class of `u` equals its orbital integral over `G₁`. There are two `U`-classes when
`U ≠ G₁` and the centralizer of `u` lies in `U`, represented by `u` and `g⁻¹ u g`
for `g ∉ U`. In the other cases there is one `U`-class. -/
theorem sum_orbitalIntegral_unitary_eq (μ : Measure G₁) [IsHaarMeasure μ] (u : U)
    (hu : IsSemisimple D C u.val.val) {c : ℝ} (hc : 0 < c)
    (μH : Measure (twistedCentralizer (MonoidHom.id G₁) (u : G₁))) [IsHaarMeasure μH]
    [IsMulRightInvariant μH] {V : Submodule ℝ M}
    (hV : ∀ X, X ∈ V ↔ s X = -X ∧ Commute X (pointMatrices D C u.val.val))
    (hμH : KottwitzReal.HasTraceDensity μH (fun h => pointMatrices D C h.val.val) V c)
    {ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G₁) (u : G₁)))}
    (hν : IsCompatible _ μ μH ν)
    {ι : Type*} (B : Finset ι) (w : ι → U)
    (hw : ∀ b ∈ B, IsConj (u : G₁) (w b : G₁))
    (hdist : ∀ b ∈ B, ∀ b' ∈ B, IsConj (w b) (w b') → b = b')
    (hex : ∀ x : U, IsConj (u : G₁) (x : G₁) → ∃ b ∈ B, IsConj (w b) x)
    (η : ∀ b, Measure (twistedCentralizer (MonoidHom.id U) (w b)))
    [∀ b, IsHaarMeasure (η b)] [∀ b, IsMulRightInvariant (η b)]
    (hη : ∀ b, KottwitzReal.HasTraceDensity (η b) (fun h => pointMatrices D C h.val.val.val)
      (skewCommutant s (pointMatrices D C (w b).val.val)) c)
    (νU : ∀ b, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id U) (w b))))
    (hνU : ∀ b, IsCompatible _ (unitaryRestriction D μ) (η b) (νU b))
    (F : G₁ → ℂ) (hF : Integrable (twistedOrbitFunction (MonoidHom.id G₁) (u : G₁) F) ν) :
    ∑ b ∈ B, orbitalIntegral (w b) (νU b) (fun v : U => F v) =
      orbitalIntegral (u : G₁) ν F := by
  obtain rfl : V = skewCommutant s (pointMatrices D C u.val.val) :=
    Submodule.ext fun X => (hV X).trans Iff.rfl
  have := isMulRightInvariant_normOne D C μ
  obtain ⟨ν₀, hν₀, -⟩ := exists_unitaryOrbitMeasures D C μ u μH (fun _ => Iff.rfl) hμH
  have hη₀ := hasTraceDensity_unitaryCentralizerRestriction D C u (fun _ => Iff.rfl) hμH
  have hval : ∀ b, ∀ g : G₁, unitaryConj D g u = w b →
      orbitalIntegral (w b) (νU b) (fun v : U => F v) =
        orbitalIntegral u ν₀ (fun v : U => F (g⁻¹ * v * g)) := fun b g hg =>
    orbitalIntegral_eq_of_unitaryConj_eq D C μ g u hu hc _ hη₀ ν₀ hν₀ hg (η b) (hη b) (νU b)
      (hνU b) (fun v : U => F v)
  have hvalU : ∀ k : U, orbitalIntegral u ν₀ (fun v : U => F ((k : G₁)⁻¹ * v * k)) =
      orbitalIntegral u ν₀ (fun v : U => F v) := fun k =>
    (orbitalValues_comp_unitaryConj_of_mem D μ u hν₀ k (fun v : U => F v)).2
  have hconjG : ∀ x : U, IsConj (u : G₁) (x : G₁) → ∃ g : G₁, unitaryConj D g u = x := by
    intro x hx
    obtain ⟨c', hc'⟩ := isConj_iff.mp hx
    exact ⟨c'⁻¹, Subtype.ext (by rw [unitaryConj_apply_coe, inv_inv]; exact hc')⟩
  have hconjU : ∀ x y : U, IsConj x y → ∃ k : U, unitaryConj D (k : G₁) x = y := by
    intro x y hxy
    obtain ⟨k, hk⟩ := isConj_iff.mp hxy
    refine ⟨k⁻¹, Subtype.ext ?_⟩
    rw [unitaryConj_apply_coe]
    have h := congrArg Subtype.val hk
    push_cast at h ⊢
    simpa only [inv_inv] using h
  have hisConjU : ∀ (k : U) (x y : U), unitaryConj D (k : G₁) x = y → IsConj x y := by
    intro k x y h
    refine isConj_iff.mpr ⟨k⁻¹, Subtype.ext ?_⟩
    have h' := congrArg Subtype.val h
    rw [unitaryConj_apply_coe] at h'
    push_cast
    simpa only [inv_inv] using h'
  by_cases hsplit : (∀ h ∈ twistedCentralizer (MonoidHom.id G₁) (u : G₁), h ∈ U) ∧
      ∃ g : G₁, g ∉ U
  · -- two `U`-classes
    obtain ⟨hsub, gm, hgm⟩ := hsplit
    have htype : ∀ g g' : G₁, unitaryConj D g u = unitaryConj D g' u → (g ∈ U ↔ g' ∈ U) := by
      intro g g' h
      have h' := congrArg Subtype.val h
      simp only [unitaryConj_apply_coe] at h'
      have hmem : g' * g⁻¹ ∈ twistedCentralizer (MonoidHom.id G₁) (u : G₁) := by
        rw [mem_twistedCentralizer, MonoidHom.id_apply]
        calc (g' * g⁻¹)⁻¹ * (u : G₁) * (g' * g⁻¹) = g * (g'⁻¹ * u * g') * g⁻¹ := by group
          _ = g * (g⁻¹ * u * g) * g⁻¹ := by rw [← h']
          _ = u := by group
      have hk := hsub _ hmem
      constructor
      · intro hg
        simpa using Subgroup.mul_mem _ hk hg
      · intro hg'
        simpa using Subgroup.mul_mem _ (Subgroup.inv_mem _ hk) hg'
    obtain ⟨b₁, hb₁, hb₁c⟩ := hex u (IsConj.refl _)
    obtain ⟨k₁, hk₁⟩ := hconjU _ _ hb₁c.symm
    have hm : IsConj (u : G₁) ((unitaryConj D gm u : U) : G₁) :=
      isConj_iff.mpr ⟨gm⁻¹, by rw [unitaryConj_apply_coe, inv_inv]⟩
    obtain ⟨b₂, hb₂, hb₂c⟩ := hex _ hm
    obtain ⟨k₂, hk₂⟩ := hconjU _ _ hb₂c.symm
    have hg₂u : unitaryConj D (gm * k₂) u = w b₂ := by
      rw [← hk₂]
      apply Subtype.ext
      simp only [unitaryConj_apply_coe]
      group
    have hg₂U : gm * (k₂ : G₁) ∉ U := fun h =>
      hgm (by simpa using Subgroup.mul_mem _ h (Subgroup.inv_mem _ k₂.property))
    have hne : b₁ ≠ b₂ := by
      intro h
      rw [← h] at hg₂u
      exact hg₂U ((htype _ _ (hk₁.trans hg₂u.symm)).mp k₁.property)
    have hB : B = {b₁, b₂} := by
      ext b
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hb
        obtain ⟨g, hg⟩ := hconjG _ (hw b hb)
        by_cases hgU : g ∈ U
        · left
          exact (hdist b₁ hb₁ b hb
            ((hisConjU k₁ u (w b₁) hk₁).symm.trans (hisConjU ⟨g, hgU⟩ u (w b) hg))).symm
        · right
          have hk : (gm * (k₂ : G₁))⁻¹ * g ∈ U := inv_mul_mem_normOneUnitary_of_not_mem D hg₂U hgU
          refine (hdist b₂ hb₂ b hb (hisConjU ⟨_, hk⟩ (w b₂) (w b) ?_)).symm
          rw [← hg₂u, ← hg]
          apply Subtype.ext
          simp only [unitaryConj_apply_coe]
          group
      · rintro (rfl | rfl) <;> assumption
    rw [hB, Finset.sum_pair hne, hval b₁ (k₁ : G₁) hk₁, hvalU k₁, hval b₂ _ hg₂u]
    exact (orbitalIntegral_eq_add_of_centralizer_le U u (isOpen_normOneUnitary σ)
      (fun h => hsub h h.property) hg₂U
      (fun x hx => mul_inv_mem_normOneUnitary_of_not_mem D hx hg₂U) rfl hν hν₀ F hF).symm
  · -- one `U`-class
    have hsingle : ∀ g : G₁, ∃ k : U, unitaryConj D (k : G₁) u = unitaryConj D g u := by
      intro g
      by_cases hg : g ∈ U
      · exact ⟨⟨g, hg⟩, rfl⟩
      · have hnot : ¬ ∀ h ∈ twistedCentralizer (MonoidHom.id G₁) (u : G₁), h ∈ U :=
          fun hsub => hsplit ⟨hsub, g, hg⟩
        push Not at hnot
        obtain ⟨h₁, hh₁, hh₁U⟩ := hnot
        refine ⟨⟨h₁ * g, mul_mem_normOneUnitary_of_not_mem D hh₁U hg⟩, Subtype.ext ?_⟩
        simp only [unitaryConj_apply_coe]
        have hc1 : h₁⁻¹ * (u : G₁) * h₁ = u := hh₁
        calc (h₁ * g)⁻¹ * (u : G₁) * (h₁ * g) = g⁻¹ * (h₁⁻¹ * u * h₁) * g := by group
          _ = g⁻¹ * u * g := by rw [hc1]
    obtain ⟨b₀, hb₀, hb₀c⟩ := hex u (IsConj.refl _)
    obtain ⟨k₀, hk₀⟩ := hconjU _ _ hb₀c.symm
    have hB : B = {b₀} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hb₀, fun b hb => ?_⟩
      obtain ⟨g, hg⟩ := hconjG _ (hw b hb)
      obtain ⟨k, hk⟩ := hsingle g
      exact (hdist b₀ hb₀ b hb ((hisConjU k₀ u (w b₀) hk₀).symm.trans
        (hisConjU k u (w b) (hk.trans hg)))).symm
    rw [hB, Finset.sum_singleton, hval b₀ (k₀ : G₁) hk₀, hvalU k₀]
    by_cases hall : ∀ x : G₁, x ∈ U
    · exact (orbitalIntegral_eq_of_forall_mem U u (isOpen_normOneUnitary σ) hall rfl hν hν₀
        F).symm
    · push Not at hall
      obtain ⟨g, hg⟩ := hall
      have hnot : ¬ ∀ h ∈ twistedCentralizer (MonoidHom.id G₁) (u : G₁), h ∈ U :=
        fun hsub => hsplit ⟨hsub, g, hg⟩
      push Not at hnot
      obtain ⟨h₁, hh₁, hh₁U⟩ := hnot
      exact (orbitalIntegral_eq_of_centralizer_not_le U u (isOpen_normOneUnitary σ) hh₁ hh₁U
        (fun x hx => inv_mul_mem_normOneUnitary_of_not_mem D hh₁U hx) rfl hν hν₀ F).symm

end Orbits

end Langlands.Shimura.KottwitzReal
