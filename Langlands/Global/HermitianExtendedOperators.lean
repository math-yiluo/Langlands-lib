import Langlands.Global.HermitianExtendedDiscrepancy
import Langlands.Global.HermitianLeviTests

/-! # Phase covariance on an extended Hermitian space -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
    {d : ℕ} (e : Basis (Fin d) ℚ ((ι → D) × D × D))
local notation "A" => ℝ ⊗[ℚ] D
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Af ⊗[ℚ] D
local notation "Z" => adelicPlaneSpace ι D
open Set
open scoped Classical ENNReal Pointwise
local notation "X" => planeSpaceOver ι D ℝ
local notation "Xf" => planeSpaceOver ι D Af
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := D) Af).isClosedEmbedding.locallyCompactSpace
open Langlands.Automorphic.CuspidalWhittaker
open Filter Metric
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowVector ℚ d) := borel _
private local instance : BorelSpace (RowVector ℚ d) := ⟨rfl⟩
private local instance : ContinuousSMul Af F := IsModuleTopology.toContinuousSMul Af F
private local instance : BorelSpace Z := inferInstance
private local instance : SecondCountableTopology Z := inferInstance
private local instance : SigmaCompactSpace Z := inferInstance
private local instance : SigmaFinite (planeHaar e) := inferInstance
private local instance : MeasurableAdd₂ Z := ⟨continuous_add.measurable⟩
private local instance : MeasurableNeg Z := ⟨continuous_neg.measurable⟩
private local instance : (planeHaar e).Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
private local instance : (planeHaar e).IsNegInvariant := IsAddHaarMeasure.isNegInvariant_of_regular _

variable (θ : AlgebraInvolution ℚ D) (c : ι → D)
local notation "P" => adelicPlanePairing θ c
local notation "μ₀" => planeHaar e
local notation "FT" => phaseFourier μ₀ P
local notation "p₀" => (planeBlockIndex θ ι + 2 * finrank ℝ θ.realSkew)
local notation "Z₃" => ((A × A × A) × (F × F × F))
local notation "H" => FramePhasePerm (B := D)

/-- Retain one diagonal coordinate and the two hyperbolic coordinates. -/
def planeTriple (i : ι) (x : Z) : Z₃ := ((x.1.1 i,x.1.2), (x.2.1 i,x.2.2))

/-- Projection of a phase point to the corresponding pair of triples. -/
def planePhaseTriple (i : ι) (p : Z × Z) : Z₃ × Z₃ := (planeTriple i p.1,planeTriple i p.2)

/-- Test functions carrying the action of the rational transformations. -/
abbrev PlaneWignerSpace := {f : Z → ℂ // IsPlaneWignerTest e θ c f}
local notation "W" => PlaneWignerSpace e θ c
local notation "G" => Equiv.Perm W

/-- The phase permutation of the extended space intertwines all projections
with the same triple permutation and preserves Wigner magnitudes jointly
with the action on tests. -/
def PlaneWignerCovariant (g : G) (M : H) : Prop :=
  ∃ L : Equiv.Perm (Z × Z), (∀ i p, planePhaseTriple i (L p) = M (planePhaseTriple i p)) ∧
    ∀ (f : W) (p : Z × Z), ‖phaseWigner μ₀ P (g f).val (L p).1 (L p).2‖ =
      ‖phaseWigner μ₀ P f.val p.1 p.2‖

section Group
variable {e θ c}

theorem PlaneWignerCovariant.mul {g g' : G} {M M' : H} (h : PlaneWignerCovariant e θ c g M)
    (h' : PlaneWignerCovariant e θ c g' M') : PlaneWignerCovariant e θ c (g * g') (M * M') := by
  obtain ⟨L,hL,hw⟩ := h
  obtain ⟨L',hL',hw'⟩ := h'
  refine ⟨L * L',fun i p => ?_,fun f p => (hw (g' f) (L' p)).trans (hw' f p)⟩
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hL,hL']

theorem PlaneWignerCovariant.inv {g : G} {M : H} (h : PlaneWignerCovariant e θ c g M) :
    PlaneWignerCovariant e θ c g⁻¹ M⁻¹ := by
  obtain ⟨L,hL,hw⟩ := h
  refine ⟨L⁻¹,fun i p => ?_,fun f p => ?_⟩
  · apply M.injective
    rw [← hL]
    simp
  · simpa using (hw (g⁻¹ f) (L⁻¹ p)).symm
end Group

/-- Dilation of only the real component. -/
def planeStretch (t : ℝ) : Z →+ Z where
  toFun x := (t • x.1,x.2)
  map_zero' := by simp
  map_add' x y := by simp [smul_add]

omit [Fintype ι] [Module.Finite ℚ D] in
@[simp] theorem planeStretch_apply (t : ℝ) (x : Z) : planeStretch t x = (t • x.1,x.2) := rfl

private theorem integral_stretch {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace J]
    (dx : Measure E) [dx.IsAddHaarMeasure] (ν : Measure J) [SFinite ν]
    {t : ℝ} (ht : 0 < t) (f : E × J → ℂ) :
    (∫ x, f (t • x.1,x.2) ∂dx.prod ν) = (↑(t ^ finrank ℝ E)⁻¹ : ℂ) * ∫ x, f x ∂dx.prod ν := by
  have hm : MeasurableEmbedding (Prod.map (fun x : E => t • x) (id : J → J)) := by
    let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero t ht.ne').toMeasurableEquiv
    exact (e.prodCongr (MeasurableEquiv.refl J)).measurableEmbedding
  change (∫ x, f (Prod.map (fun x : E => t • x) (id : J → J) x) ∂dx.prod ν) = _
  rw [← hm.integral_map, ← Measure.map_prod_map dx ν (measurable_const_smul t) measurable_id,
    Measure.map_id, Measure.map_addHaar_smul dx ht.ne', Measure.prod_smul_left,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity),
    Complex.real_smul]

omit [Module.Finite ℚ D] in
theorem adelicPlanePairing_stretch {t : ℝ} (ht : t ≠ 0) (x y : Z) :
    P (planeStretch t x) (planeStretch t⁻¹ y) = P x y := by
  simp only [adelicPlanePairing,planeStretch_apply,map_smul,LinearMap.smul_apply,inv_smul_smul₀ ht]

variable [IsSimpleRing D]

theorem phaseWigner_planeDilation (hθ : θ.IsSecondKind) (f : Z → ℂ) {t : ℝ} (ht : 0 < t) (x y : Z) :
    phaseWigner μ₀ P (adelicPlaneDilation θ t f) x y =
      phaseWigner μ₀ P f (planeStretch t x) (planeStretch t⁻¹ y) := by
  refine phaseWigner_change μ₀ P f (planeStretch t) (planeStretch t⁻¹)
    (t ^ p₀) ?_ (adelicPlanePairing_stretch θ c ht.ne') x y
  intro g
  let dx : Measure X := addHaar
  let : dx.IsAddHaarMeasure := inferInstanceAs (addHaar : Measure X).IsAddHaarMeasure
  obtain ⟨ν,hν,hm⟩ := exists_addHaar_prod_right dx μ₀
  have hd : finrank ℝ X = p₀ * 2 := (finrank_realPlaneSpace θ hθ).trans (mul_comm _ _)
  simp only [planeStretch_apply, ← hm]
  rw [integral_stretch dx ν ht, hd, pow_mul t p₀ 2, ← mul_assoc, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

section Stability
variable {e θ c}

omit [IsSimpleRing D] [Module.Finite ℚ D] in
theorem IsPlaneRowTest.smul_real {f : Z → ℂ} (h : IsPlaneRowTest e f) (t : ℝ) :
    IsPlaneRowTest e (fun x => t • f x) := by
  obtain ⟨hc,hi,a,ha,hs,hd⟩ := h
  refine ⟨hc.const_smul t, hi.smul t,a,ha,?_,?_⟩
  · intro x hx
    apply hs x
    exact fun he => hx (by change t • planeRowTest e f x = 0; rw [he,smul_zero])
  · intro k
    obtain ⟨M,hM⟩ := hd k
    refine ⟨‖t‖ * M,fun x => ?_⟩
    simp only [planeRowTest,Function.comp_apply,norm_smul,mul_left_comm _ ‖t‖]
    exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)

theorem IsPlaneWignerTest.dilation {f : Z → ℂ} (h : IsPlaneWignerTest e θ c f)
    (hθ : θ.IsSecondKind) {t : ℝ} (ht : 0 < t) : IsPlaneWignerTest e θ c (adelicPlaneDilation θ t f) := by
  let U : X ≃L[ℝ] X := (LinearEquiv.smulOfNeZero ℝ X t ht.ne').toContinuousLinearEquiv
  have hr := (h.1.split U (Homeomorph.refl Xf)).smul_real (t ^ p₀)
  refine ⟨hr,h.2.transport id _
    (fun _ x _ => planeStretch t x) (fun _ _ y => planeStretch t⁻¹ y) ?_
    (fun K hK => ⟨K,hK,fun _ _ _ h => h⟩) (max 1 (max ‖t⁻¹‖ ‖t‖)) (le_max_left _ _) ?_⟩
  · intro _ x y
    exact (congrArg norm (phaseWigner_planeDilation e θ c hθ f ht x y)).le
  intro _ x y
  let C := max 1 (max ‖t⁻¹‖ ‖t‖)
  change ‖(x.1,y.1)‖ ≤ C * ‖(t • x.1,t⁻¹ • y.1)‖
  change max ‖x.1‖ ‖y.1‖ ≤ C * max ‖t • x.1‖ ‖t⁻¹ • y.1‖
  apply max_le
  · calc
      _ = ‖t⁻¹‖ * ‖t • x.1‖ := by rw [← norm_smul,inv_smul_smul₀ ht.ne']
      _ ≤ _ := mul_le_mul (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _)
        (norm_nonneg _) (by positivity)
  · calc
      _ = ‖t‖ * ‖t⁻¹ • y.1‖ := by rw [← norm_smul,smul_inv_smul₀ ht.ne']
      _ ≤ _ := mul_le_mul (le_max_of_le_right (le_max_right _ _)) (le_max_right _ _)
        (norm_nonneg _) (by positivity)
end Stability

variable (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i)) (hθ : θ.IsSecondKind)

omit [IsSimpleRing D] [Module.Finite ℚ D] in
private theorem conjugate_pairing (x y : Z) :
    (P y x : ℂ) = star (P (-x) y : ℂ) := by
  have he : P 0 y = 1 := by
    have h := adelicPlanePairing_add_left θ c 0 0 y
    rw [zero_add] at h
    exact (mul_left_cancel (show P 0 y * P 0 y = P 0 y * 1 by rw [← h,mul_one]))
  have hn : P (-x) y = (P x y)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← adelicPlanePairing_add_left,add_neg_cancel,he]
  rw [adelicPlanePairing_swap,hn,Circle.coe_inv_eq_conj]
  exact (star_star _).symm

/-- Fourier transformation on Wigner tests. -/
def planeWignerFourierMap (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i)) (f : W) : W :=
  ⟨FT f.val,f.property.fourier hc hu⟩

local notation "J" => planeWignerFourierMap e θ c hc hu

private theorem twice_fourier (f : W) (x : Z) : (J (J f)).val x = f.val (-x) := by
  rw [← f.property.inversion hc hu (-x)]
  change (∫ y, FT f.val y * (P y x : ℂ) ∂μ₀) = _
  exact integral_congr_ae (ae_of_all _ fun y => congrArg (FT f.val y * ·) (conjugate_pairing θ c x y))

private theorem four_fourier (f : W) : J (J (J (J f))) = f := by
  apply Subtype.ext
  funext x
  rw [twice_fourier,twice_fourier,neg_neg]

/-- Fourier transformation with inverse the third power. -/
def planeWignerFourier (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i)) : G where
  toFun := planeWignerFourierMap e θ c hc hu
  invFun f := planeWignerFourierMap e θ c hc hu (planeWignerFourierMap e θ c hc hu
    (planeWignerFourierMap e θ c hc hu f))
  left_inv := four_fourier e θ c hc hu
  right_inv := four_fourier e θ c hc hu

theorem planeWignerCovariant_fourier : PlaneWignerCovariant e θ c (planeWignerFourier e θ c hc hu)
    framePhaseRotation := by
  let L : Equiv.Perm (Z × Z) := {
    toFun p := (-p.2,p.1)
    invFun p := (p.2,-p.1)
    left_inv p := by simp
    right_inv p := by simp }
  refine ⟨L,fun _ _ => rfl,?_⟩
  rintro f ⟨x,y⟩
  change ‖phaseWigner μ₀ P (FT f.val) (-y) x‖ = ‖phaseWigner μ₀ P f.val x y‖
  have h := f.property.1
  have h' := f.property.transform
  rw [phaseWigner_fourier μ₀ P f.val (adelicPlanePairing_add_right θ c) (adelicPlanePairing_swap θ c)
    (measurable_planePairing θ c) h.1.measurable h.2.1 h'.1.measurable h'.2.1
    (f.property.inversion hc hu),neg_neg,norm_mul,Circle.norm_coe,one_mul]

omit [IsSimpleRing D] [Module.Finite ℚ D] in
private theorem dilation_cancel {t : ℝ} (ht : 0 < t) (f : Z → ℂ) :
    adelicPlaneDilation θ t⁻¹ (adelicPlaneDilation θ t f) = f := by
  funext z
  simp [adelicPlaneDilation,smul_inv_smul₀ ht.ne']
  exact inv_mul_cancel_left₀ (by exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne')) _

/-- Normalized positive dilation as a permutation. -/
def planeWignerDilation (hθ : θ.IsSecondKind) (t : ℝ) (ht : 0 < t) : G where
  toFun f := ⟨adelicPlaneDilation θ t f.val, f.property.dilation hθ ht⟩
  invFun f := ⟨adelicPlaneDilation θ t⁻¹ f.val, f.property.dilation hθ (inv_pos.mpr ht)⟩
  left_inv f := Subtype.ext (dilation_cancel θ ht f.val)
  right_inv f := Subtype.ext (by simpa only [inv_inv] using dilation_cancel θ (inv_pos.mpr ht) f.val)

theorem planeWignerCovariant_dilation (t : ℝ) (ht : 0 < t) :
    PlaneWignerCovariant e θ c (planeWignerDilation e θ c hθ t ht) (framePhaseScale t ht) := by
  let L : Equiv.Perm (Z × Z) := {
    toFun p := (planeStretch t⁻¹ p.1,planeStretch t p.2)
    invFun p := (planeStretch t p.1,planeStretch t⁻¹ p.2)
    left_inv p := by simp [smul_inv_smul₀ ht.ne',inv_smul_smul₀ ht.ne']
    right_inv p := by simp [smul_inv_smul₀ ht.ne',inv_smul_smul₀ ht.ne'] }
  refine ⟨L,fun _ _ => rfl,?_⟩
  rintro f ⟨x,y⟩
  change ‖phaseWigner μ₀ P (adelicPlaneDilation θ t f.val) (planeStretch t⁻¹ x) (planeStretch t y)‖ = _
  rw [phaseWigner_planeDilation e θ c hθ f.val ht]
  simp [smul_inv_smul₀ ht.ne',inv_smul_smul₀ ht.ne']

end Langlands.Global.WeilSiegel
