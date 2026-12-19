import Langlands.Covering.KazhdanPatterson.KPTraceSquarePowers
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSphericalInfinity
import Langlands.Global.ArchimedeanCompact

/-! # Square powers of concentrated nonnegative tests detecting a spherical source -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure Global Automorphic
open Langlands.TraceFormula ArchimedeanGL ArchimedeanUnitary KPArchRadial
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Hecke
open scoped Classical CompactlySupported ComplexConjugate Pointwise _root_.Topology

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "I" => NumberField.InfinitePlace K
local notation "G" => InfiniteAdelicGL K (r+1)
local notation "ν" => leftHaarMeasure K (r+1)
private local instance {F : Type} [CommRing F] [TopologicalSpace F] (n : ℕ) :
    MeasurableSpace (GeneralLinear n F) := borel _
private local instance {F : Type} [CommRing F] [TopologicalSpace F] (n : ℕ) :
    BorelSpace (GeneralLinear n F) := ⟨rfl⟩
private local instance : SecondCountableTopology (InfiniteAdelicGL K (r+1)) :=
  infiniteGL_secondCountableTopology K (r+1)

section Compact

/-- The maximal compact subgroup at one infinite place `v`, read in the coordinate at `v`:
the elements whose insertion at `v` (with `1` at the other infinite places) lies in the
standard maximal compact subgroup at infinity. It is the orthogonal group at a real place
and the unitary group at a complex place. -/
def kpInfiniteCompactAt (n : ℕ) (v : NumberField.InfinitePlace K) :
    Set (GeneralLinear n v.Completion) :=
  {k | (infiniteAdelicGLCoordinates K n).symm (Pi.mulSingle v k) ∈ standardInfiniteCompact K n}

/-- An element at infinity whose coordinates all lie in the local maximal compacts lies in
the standard maximal compact subgroup. -/
theorem symm_mem_standardInfiniteCompact {n : ℕ} (x : ∀ v : I, GeneralLinear n v.Completion)
    (hx : ∀ v, x v ∈ kpInfiniteCompactAt n v) :
    (infiniteAdelicGLCoordinates K n).symm x ∈ standardInfiniteCompact K n := by
  suffices h : ∀ s : Finset I, (infiniteAdelicGLCoordinates K n).symm
      (fun v => if v ∈ s then x v else 1) ∈ standardInfiniteCompact K n by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (fun v : I => if v ∈ (∅ : Finset I) then x v else (1 : GeneralLinear n v.Completion)) = 1 := by
      funext v
      simp
    rw [h1, map_one]
    exact Subgroup.one_mem _
  | insert a s ha ih =>
    have h1 : (fun v : I => if v ∈ insert a s then x v else (1 : GeneralLinear n v.Completion)) =
        (fun v => if v ∈ s then x v else 1) * Pi.mulSingle a (x a) := by
      funext v
      by_cases hv : v = a
      · subst hv
        simp [ha]
      · simp [hv]
    rw [h1, map_mul]
    exact Subgroup.mul_mem _ ih (hx a)

theorem isCompact_kpInfiniteCompactAt (n : ℕ) (v : I) : IsCompact (kpInfiniteCompactAt n v) := by
  let e := infiniteAdelicGLCoordinates K n
  have hc : Continuous fun k : GeneralLinear n v.Completion => e.symm (Pi.mulSingle v k) :=
    e.symm.continuous.comp (continuous_mulSingle (A := fun w : I => GeneralLinear n w.Completion) v)
  refine ((isCompact_standardInfiniteCompact K n).image
    ((continuous_apply v).comp e.continuous)).of_isClosed_subset
    ((isClosed_standardInfiniteCompact K n).preimage hc) fun k hk => ?_
  refine ⟨e.symm (Pi.mulSingle v k), hk, ?_⟩
  change e (e.symm (Pi.mulSingle v k)) v = k
  rw [ContinuousMulEquiv.apply_symm_apply, Pi.mulSingle_eq_same]

/-- Open neighbourhoods of the local maximal compacts whose product lies in a given open
neighbourhood of the standard maximal compact subgroup at infinity. -/
theorem exists_kpInfiniteCompactAt_nhds {n : ℕ} {U : Set (InfiniteAdelicGL K n)} (hU : IsOpen U)
    (hKU : (standardInfiniteCompact K n : Set (InfiniteAdelicGL K n)) ⊆ U) :
    ∃ W : ∀ v : I, Set (GeneralLinear n v.Completion),
      (∀ v, IsOpen (W v) ∧ kpInfiniteCompactAt n v ⊆ W v) ∧
      ∀ y : InfiniteAdelicGL K n, (∀ v, infiniteAdelicGLCoordinates K n y v ∈ W v) → y ∈ U := by
  let e := infiniteAdelicGLCoordinates K n
  let C : Set (∀ v : I, GeneralLinear n v.Completion) := Set.univ.pi fun v => kpInfiniteCompactAt n v
  have hC : IsCompact C := isCompact_univ_pi fun v => isCompact_kpInfiniteCompactAt n v
  have hU' : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have hCU : C ⊆ e.symm ⁻¹' U := fun x hx =>
    hKU (symm_mem_standardInfiniteCompact x fun v => hx v (Set.mem_univ v))
  obtain ⟨V, hV, hCV⟩ := compact_open_separated_mul_right hC hU' hCU
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨J, -, t, ht, hJ⟩ := hV
  refine ⟨fun v => kpInfiniteCompactAt n v * interior (t v), fun v => ⟨(isOpen_interior).mul_left,
    fun k hk => ⟨k, hk, 1, mem_interior_iff_mem_nhds.mpr (ht v), mul_one k⟩⟩, fun y hy => ?_⟩
  choose k hk u hu huk using hy
  have hy : e y = k * u := (funext huk).symm
  have hmem : e y ∈ C * V :=
    hy ▸ Set.mul_mem_mul (fun v _ => hk v) (hJ fun v _ => interior_subset (hu v))
  simpa using hCV hmem

end Compact

section Detection

private theorem ofReal_prod_nonneg (z : I → ℂ) (hz : ∀ v, 0 ≤ (z v).re ∧ (z v).im = 0) :
    0 ≤ (∏ v, z v).re ∧ (∏ v, z v).im = 0 ∧
      ((∀ v, 0 < (z v).re) → 0 < (∏ v, z v).re) := by
  have hr : ∏ v, z v = ((∏ v, (z v).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun v _ => Complex.ext rfl (hz v).2
  rw [hr, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Finset.prod_nonneg fun v _ => (hz v).1, rfl,
    fun h => Finset.prod_pos fun v _ => h v⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : InfiniteAdelicGL K (r+1) →* (H →L[ℂ] H)) (hu : IsUnitaryRepresentation π)
  (T : SmoothCompactKernel K (r+1) → (H →L[ℂ] H))
  (hint : ∀ g, IsIntegratedOperator (leftHaarMeasure K (r+1)) π g (T g))

include hu hint in
/-- A vector fixed by the standard maximal compact gives an open neighbourhood of that
compact on which every nonnegative test, positive at the identity, acts nontrivially. -/
theorem exists_positive_detection_nhds (x : H) (hx : x ≠ 0)
    (hfix : ∀ k : standardInfiniteCompact K (r+1), π k.val x = x) :
    ∃ U : Set G, IsOpen U ∧ (standardInfiniteCompact K (r+1) : Set G) ⊆ U ∧
      ∀ g : SmoothCompactKernel K (r+1), Function.support g.val.val ⊆ U → 0 < (g.val.val 1).re →
        (∀ y, 0 ≤ (g.val.val y).re ∧ (g.val.val y).im = 0) → T g ≠ 0 := by
  have hc : Continuous (fun y : G => π y x) := hu.1.comp (continuous_id.prodMk continuous_const)
  let L := Complex.reCLM.comp (innerSL ℂ x |>.restrictScalars ℝ)
  have hxx : 0 < L x := by
    change 0 < RCLike.re (inner ℂ x x)
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact pow_pos (norm_pos_iff.mpr hx) 2
  let U := {y : G | 0 < L (π y x)}
  refine ⟨U, isOpen_lt continuous_const (L.continuous.comp hc), ?_, ?_⟩
  · intro k hk
    change 0 < L (π k x)
    rwa [hfix ⟨k, hk⟩]
  intro g hs h1 hnn
  let f := fun y : G => g.val.val y • π y x
  have hf : Continuous f := (ArchimedeanGL.continuous K (r+1) g.val).smul hc
  have hi : Integrable f ν := hf.integrable_of_hasCompactSupport g.property.smul_right
  have he (y : G) : L (f y) = (g.val.val y).re * L (π y x) := by
    have hreal : g.val.val y = ((g.val.val y).re : ℂ) := Complex.ext rfl (hnn y).2
    unfold f
    conv_lhs => rw [hreal, Complex.coe_smul, map_smul, smul_eq_mul]
  have hpos : 0 < ∫ y, L (f y) ∂ν := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := 1) (L.continuous.comp hf)
      (L.integrable_comp hi) (fun y => ?_) ?_
    · change 0 ≤ L (f y)
      rw [he]
      by_cases hy : g.val.val y = 0
      · simp [hy]
      exact mul_nonneg (hnn y).1 (le_of_lt (show 0 < L (π y x) from hs hy))
    · rw [he, map_one, one_apply_eq_self]
      exact (mul_pos h1 hxx).ne'
  intro hz
  apply hpos.ne'
  rw [L.integral_comp_comm hi]
  change L (∫ y, g.val.val y • π y x ∂ν) = 0
  rw [← hint g x, hz, zero_apply, map_zero]

end Detection

section Global
variable (m : ∀ v : NumberField.InfinitePlace K, Measure (GeneralLinear (r+1) v.Completion)) [∀ v, (m v).IsHaarMeasure]

local notation "δ" => infiniteAdelicProductHaar K (r+1) m

private local instance concentratedProductHaar : Measure.IsHaarMeasure δ :=
  isHaarMeasure_infiniteAdelicProductHaar K (r+1) m

omit [NumberField K] in
private theorem integrated_congr' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (μ : Measure G) (σ : G →* (H →L[ℂ] H)) (hn : ∀ g x, ‖σ g x‖ = ‖x‖)
    (hm : ∀ x, AEStronglyMeasurable (fun g => σ g x) μ) {f f' : G → ℂ} (h : f = f')
    (hf : Integrable f μ) (hf' : Integrable f' μ) :
    integratedIsometricAction μ σ hn hm f hf = integratedIsometricAction μ σ hn hm f' hf' := by
  subst h
  rfl

/-- If the tensor of local tests `b_v` acts nontrivially in a unitary representation, so
does the tensor of their local squares `b_v^♯ ⋆ b_v`. -/
theorem kpSquarePowerKernel_ne_zero_of_tensor {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : G →* (H →L[ℂ] H))
    (hu : IsUnitaryRepresentation π)
    (T : SmoothCompactKernel K (r+1) → (H →L[ℂ] H)) (hint : ∀ g, IsIntegratedOperator ν π g (T g))
    (b : ∀ v : I, C_c(GeneralLinear (r+1) v.Completion, ℂ))
    (hb : ∀ v, IsSmoothInfiniteLocalTest v (b v))
    (hne : T (archimedeanSmoothTensor b hb) ≠ 0) : T (kpSquarePowerKernel m hb 0) ≠ 0 := by
  let d := infiniteAdelicProductHaar K (r+1) m
  have : Measure.IsHaarMeasure d := isHaarMeasure_infiniteAdelicProductHaar K (r+1) m
  have hc (x : H) : Continuous fun y => π y x := hu.1.comp (continuous_id.prodMk continuous_const)
  have hn (y : G) (x : H) : ‖π y x‖ = ‖x‖ :=
    (LinearMap.norm_map_iff_inner_map_map (π y)).mpr (hu.2 y) x
  have hm (x : H) : AEStronglyMeasurable (fun y => π y x) d := (hc x).aestronglyMeasurable
  let c := haarScalarFactor d ν
  have he (g : SmoothCompactKernel K (r+1)) (hg : Integrable g.val.val d) :
      integratedIsometricAction d π hn hm g.val.val hg = (c : ℂ) • T g := by
    ext1 x
    change (∫ y, g.val.val y • π y x ∂d) = (c : ℂ) • T g x
    have hd : d = c • ν := isMulLeftInvariant_eq_smul d ν
    rw [hint g x, hd, integral_smul_nnreal_measure, NNReal.smul_def, Complex.coe_smul]
  have hint' (φ : SmoothCompactKernel K (r+1)) : Integrable φ.val.val d :=
    (ArchimedeanGL.continuous K (r+1) φ.val).integrable_of_hasCompactSupport φ.property
  let g := archimedeanSmoothTensor b hb
  have hgb : (archimedeanTensorTest K (r+1) b : G → ℂ) = g.val.val := rfl
  have hb0 : Integrable (archimedeanTensorTest K (r+1) b : G → ℂ) d := hint' g
  have hT : integratedIsometricAction d π hn hm _ hb0 = (c : ℂ) • T g :=
    (integrated_congr' d π hn hm hgb hb0 (hint' g)).trans (he g (hint' g))
  have hpow : (c : ℂ) • T (kpSquarePowerKernel m hb 0) =
      (star (integratedIsometricAction d π hn hm _ hb0) *
        integratedIsometricAction d π hn hm _ hb0) ^ (0 + 1) :=
    (he _ (hint' (kpSquarePowerKernel m hb 0))).symm.trans
      (integratedIsometricAction_archimedeanPositivePower K (r+1) m π hn hm b 0 hb0
        (hint' (kpSquarePowerKernel m hb 0)))
  have hc0 : (c : ℂ) ≠ 0 := by
    have := (haarScalarFactor_pos_of_isHaarMeasure d ν).ne'
    exact_mod_cast this
  intro h
  rw [h, smul_zero, zero_add, pow_one, eq_comm, star_mul_self_eq_zero, hT] at hpow
  exact hne (by rw [← inv_smul_smul₀ hc0 (T g), hpow, smul_zero])

/-- Nonnegative local tests, positive at the identity and supported in the neighbourhoods
`W v`, whose tensor is supported in `U`, give a nonzero operator. -/
private theorem tensor_ne_zero_of_concentrated {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : SmoothCompactKernel K (r+1) → (H →L[ℂ] H))
    (U : Set G) (hdet : ∀ g : SmoothCompactKernel K (r+1), Function.support g.val.val ⊆ U →
        0 < (g.val.val 1).re → (∀ y, 0 ≤ (g.val.val y).re ∧ (g.val.val y).im = 0) → T g ≠ 0)
    (W : ∀ v : I, Set (GeneralLinear (r+1) v.Completion))
    (hW : ∀ y : G, (∀ v, infiniteAdelicGLCoordinates K (r+1) y v ∈ W v) → y ∈ U)
    (b : ∀ v : I, C_c(GeneralLinear (r+1) v.Completion, ℂ))
    (hb : ∀ v, IsSmoothInfiniteLocalTest v (b v))
    (hnn : ∀ v x, 0 ≤ (b v x).re ∧ (b v x).im = 0) (h1 : ∀ v, 0 < (b v 1).re)
    (hs : ∀ v, Function.support (b v) ⊆ W v) :
    T (archimedeanSmoothTensor b hb) ≠ 0 := by
  have hval (y : G) : (archimedeanSmoothTensor b hb).val.val y =
      ∏ v, b v (infiniteAdelicGLCoordinates K (r+1) y v) := rfl
  refine hdet _ (fun y hy => hW y fun v => hs v ?_) ?_ fun y => ?_
  · rw [Function.mem_support, hval] at hy
    exact fun h0 => hy (Finset.prod_eq_zero (Finset.mem_univ v) h0)
  · rw [hval, map_one]
    exact (ofReal_prod_nonneg _ fun v => hnn v _).2.2 fun v => h1 v
  · rw [hval]
    exact ⟨(ofReal_prod_nonneg _ fun v => hnn v _).1, (ofReal_prod_nonneg _ fun v => hnn v _).2.1⟩

variable [CompactSpace (AdeleQuotient K)]

/-- For a source spherical at infinity there are open neighbourhoods `W v` of the local
maximal compacts such that any nonnegative smooth local tests `b_v`, positive at the
identity and supported in `W v`, give square powers detecting the source, for every choice
of local Haar measures at infinity. -/
theorem exists_kpConcentratedSquarePowers (S : KPLinearIndex K r)
    (hs : IsCuspidalRealizationSphericalAtInfinity S.val) :
    ∃ W : ∀ v : I, Set (GeneralLinear (r+1) v.Completion),
      (∀ v, IsOpen (W v) ∧ kpInfiniteCompactAt (r+1) v ⊆ W v) ∧
      ∀ (b : ∀ v : I, C_c(GeneralLinear (r+1) v.Completion, ℂ))
        (hb : ∀ v, IsSmoothInfiniteLocalTest v (b v)),
        (∀ v x, 0 ≤ (b v x).re ∧ (b v x).im = 0) → (∀ v, 0 < (b v 1).re) →
        (∀ v, Function.support (b v) ⊆ W v) →
        KPTraceLinearPowers S (kpSquarePowerKernel m hb) (haarScalarFactor ν δ) := by
  have hu := (kpLinearInfiniteRepresentation_irreducible S).1
  obtain ⟨x, hx, hfix⟩ := kpLinearInfiniteRepresentation_spherical S hs
  obtain ⟨U, hUo, hKU, hdet⟩ := exists_positive_detection_nhds (kpLinearInfiniteRepresentation S)
    hu (kpLinearInfiniteOperator S) (kpLinearInfiniteOperator_integrated S) x hx hfix
  obtain ⟨W, hW, hWU⟩ := exists_kpInfiniteCompactAt_nhds hUo hKU
  refine ⟨W, hW, fun b hb hnn h1 hsupp => ⟨kpSquarePowerKernel_isScaledPowerFamily m hb, ?_⟩⟩
  exact kpSquarePowerKernel_ne_zero_of_tensor m (kpLinearInfiniteRepresentation S) hu
    (kpLinearInfiniteOperator S) (kpLinearInfiniteOperator_integrated S) b hb
    (tensor_ne_zero_of_concentrated (kpLinearInfiniteOperator S) U hdet W hWU b hb hnn h1 hsupp)

end Global

end Langlands.KazhdanPatterson
