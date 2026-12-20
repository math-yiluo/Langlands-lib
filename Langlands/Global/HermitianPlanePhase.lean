import Langlands.Global.HermitianPlaneDual

/-! # Quadratic phases of a diagonal block extended by a hyperbolic plane -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Langlands.Algebra Module Langlands.Automorphic.CuspidalWhittaker
open MeasureTheory MeasureTheory.Measure NumberField
open scoped TensorProduct Classical
namespace Langlands.Global.WeilSiegel
open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic

variable {ι D : Type} [Ring D]
local notation "V" => ((ι → D) × D × D)

/-- Simultaneous right multiplication in the diagonal and hyperbolic blocks. -/
def planeRight (t : D) (x : V) : V := (fun i => x.1 i * t, x.2.1 * t, x.2.2 * t)

theorem planeRight_add (t : D) (x y : V) :
    planeRight t (x + y) = planeRight t x + planeRight t y := by
  ext <;> simp [planeRight,add_mul]

theorem planeRight_mul (t u : D) (x : V) :
    planeRight (t * u) x = planeRight u (planeRight t x) := by
  simp [planeRight,mul_assoc]

/-- A unit gives an additive automorphism of the extended space. -/
def planeRightEquiv (t : Dˣ) : V ≃+ V where
  toFun := planeRight (t : D)
  invFun := planeRight (↑t⁻¹ : D)
  left_inv x := by rw [← planeRight_mul, t.mul_inv]; simp [planeRight]
  right_inv x := by rw [← planeRight_mul, t.inv_mul]; simp [planeRight]
  map_add' := planeRight_add _

variable [Fintype ι]
section Scalar
variable {R : Type} [CommRing R] [Algebra R D] (σ : AlgebraInvolution R D) (c : ι → D)
local notation "P" => extendedFramePair σ c

theorem extendedFramePair_right_left (t : D) (x y : V) :
    P (planeRight t x) y = σ t * P x y := by
  simp only [extendedFramePair,planeRight,diagonalPair_left,σ.apply_mul,mul_add,mul_assoc]

theorem extendedFramePair_right_right (t : D) (x y : V) :
    P x (planeRight t y) = P x y * t := by
  simp only [extendedFramePair,planeRight,diagonalPair_right,add_mul,mul_assoc]

/-- Trace of the Hermitian value against a frequency. -/
def planeTraceValue (t : D) (x : V) : R := regularTrace R D (t * P x x)

theorem planeTraceValue_add {t : D} (ht : σ t = t) (x y : V) :
    planeTraceValue σ c t (x + y) = planeTraceValue σ c t x + planeTraceValue σ c t y +
      planePolar σ c x (planeRight t y) := by
  have he : P (x + y) (x + y) = P x x + P x y + (P y x + P y y) := by
    change extendedFrameBilinear σ c (x + y) (x + y) = _
    rw [map_add (extendedFrameBilinear σ c),LinearMap.add_apply,map_add,map_add]
    rfl
  simp only [planeTraceValue,planePolar_apply,he,extendedFramePair_right_left,
    extendedFramePair_right_right,ht,mul_add,map_add]
  rw [regularTrace_mul_comm R D (P x y) t]
  abel

theorem planeTraceValue_neg_inv (t : Dˣ) (ht : σ t = t) (x : V) :
    planeTraceValue σ c (-(↑t⁻¹ : D)) (planeRight t.val x) = -planeTraceValue σ c t x := by
  rw [planeTraceValue,extendedFramePair_right_left,extendedFramePair_right_right,ht,neg_mul,
    ← mul_assoc (↑t⁻¹ : D),t.inv_mul,one_mul,map_neg,regularTrace_mul_comm R D _ (t : D)]
  rfl

theorem continuous_planeTraceValue [TopologicalSpace R] [IsTopologicalRing R]
    [TopologicalSpace D] [IsTopologicalRing D] [IsModuleTopology R D] [Module.Finite R D] (t : D) :
    Continuous (planeTraceValue σ c t) :=
  let h := IsModuleTopology.continuous_bilinear_of_finite_left (extendedFrameBilinear σ c)
  (IsModuleTopology.continuous_of_linearMap (regularTrace R D)).comp
    (continuous_const.mul (h.comp (continuous_id.prodMk continuous_id)))
end Scalar

variable [Algebra ℚ D] (θ : AlgebraInvolution ℚ D) (c : ι → D)
local notation "Z" => adelicPlaneSpace ι D
local notation "Af" => FiniteAdeles ℚ
section Extension
variable (S : Type) [CommRing S] [Algebra ℚ S]
local notation "W" => planeSpaceOver ι D S
local notation "E" => S ⊗[ℚ] D
local notation "Q" => planeTraceValue (θ.baseChange S) (fun i => (1:S) ⊗ₜ[ℚ] c i)
local notation "v" => extendedFrameTensor (k := ℚ) (1:S)

/-- Right multiplication by the image of a rational unit. -/
def extendedPlaneRight (t : Dˣ) : W ≃+ W :=
  planeRightEquiv (Units.map (Algebra.TensorProduct.includeRight : D →ₐ[ℚ] E).toMonoidHom t)

omit [Fintype ι] in
theorem extendedPlaneRight_diagonal (t : Dˣ) (x : V) :
    extendedPlaneRight S t (v x) = v (planeRightEquiv t x) := by
  change planeRight ((1:S) ⊗ₜ[ℚ] t.val) (v x) = _
  simp [extendedFrameTensor,planeRight,planeRightEquiv,Algebra.TensorProduct.tmul_mul_tmul]

private theorem extension_fixed (t : symmetricFrequency θ) :
    θ.baseChange S (1 ⊗ₜ[ℚ] t.val.val) = 1 ⊗ₜ[ℚ] t.val.val := by
  rw [AlgebraInvolution.baseChange_tmul,t.property]

theorem planeTraceValue_inversion (t : symmetricFrequency θ) (x : W) :
    Q (1 ⊗ₜ[ℚ] (frequencyInversion θ t).val.val) (extendedPlaneRight S t.val x) =
      -Q (1 ⊗ₜ[ℚ] t.val.val) x := by
  rw [frequencyInversion_val,Units.val_neg,TensorProduct.tmul_neg]
  let u := Units.map (Algebra.TensorProduct.includeRight : D →ₐ[ℚ] E).toMonoidHom t.val
  exact planeTraceValue_neg_inv (θ.baseChange S) _ u (extension_fixed θ S t) x

theorem planeTraceValue_extension [Module.Finite ℚ D] (t : D) (x : V) :
    Q (1 ⊗ₜ[ℚ] t) (v x) = algebraMap ℚ S (planeTraceValue θ c t x) := by
  rw [planeTraceValue,extendedFramePair_tmul,one_mul,Algebra.TensorProduct.tmul_mul_tmul,
    one_mul,regularTrace_one_tmul,planeTraceValue]
end Extension

/-- A rational unit acting on both adelic components. -/
def adelicPlaneRight (t : Dˣ) : Z ≃+ Z :=
  (extendedPlaneRight ℝ t).prodCongr (extendedPlaneRight Af t)

omit [Fintype ι] in
theorem adelicPlaneRight_diagonal (t : Dˣ) (x : V) :
    adelicPlaneRight t (planeVectorDiagonal x) = planeVectorDiagonal (planeRightEquiv t x) :=
  Prod.ext (extendedPlaneRight_diagonal ℝ t x) (extendedPlaneRight_diagonal Af t x)

omit [Fintype ι] in
theorem adelicPlaneRight_permutes (t : Dˣ) :
    ∃ e : planeVectorLattice ι D ≃ planeVectorLattice ι D,
      ∀ γ : planeVectorLattice ι D, adelicPlaneRight (ι := ι) t γ = e γ := by
  refine ⟨((planeVectorLatticeEquiv.symm.trans (planeRightEquiv t)).trans
    planeVectorLatticeEquiv).toEquiv, ?_⟩
  intro γ
  obtain ⟨x,rfl⟩ := planeVectorLatticeEquiv.surjective γ
  simp only [AddEquiv.toEquiv_eq_coe,AddEquiv.coe_toEquiv,AddEquiv.trans_apply,
    AddEquiv.symm_apply_apply,planeVectorLatticeEquiv_apply,adelicPlaneRight_diagonal]

/-- Rational symmetric unit frequency on the extended adelic space. -/
def adelicPlanePhase (t : symmetricFrequency θ) (x : Z) : Circle :=
  splitCharacter (planeTraceValue (θ.baseChange ℝ) (fun i => (1:ℝ) ⊗ₜ[ℚ] c i) (1 ⊗ₜ[ℚ] t.val.val) x.1)
    (planeTraceValue (θ.baseChange Af) (fun i => (1:Af) ⊗ₜ[ℚ] c i) (1 ⊗ₜ[ℚ] t.val.val) x.2)

theorem adelicPlanePhase_add (t : symmetricFrequency θ) (x y : Z) :
    adelicPlanePhase θ c t (x + y) = adelicPlanePhase θ c t x * adelicPlanePhase θ c t y *
      adelicPlanePairing θ c x (adelicPlaneRight t.val y) := by
  simp only [adelicPlanePhase,Prod.fst_add,Prod.snd_add,planeTraceValue_add _ _ (extension_fixed θ ℝ t),
    planeTraceValue_add _ _ (extension_fixed θ Af t),splitCharacter_add]
  rfl

theorem adelicPlanePhase_inversion (t : symmetricFrequency θ) (x : Z) :
    adelicPlanePhase θ c (frequencyInversion θ t) (adelicPlaneRight t.val x) =
      (adelicPlanePhase θ c t x)⁻¹ := by
  unfold adelicPlanePhase
  rw [← splitCharacter_neg]
  exact congrArg₂ splitCharacter (planeTraceValue_inversion θ c ℝ t x.1)
    (planeTraceValue_inversion θ c Af t x.2)

variable [Module.Finite ℚ D]

theorem adelicPlanePhase_lattice (t : symmetricFrequency θ) (γ : planeVectorLattice ι D) :
    adelicPlanePhase θ c t γ = 1 := by
  obtain ⟨x,rfl⟩ := planeVectorLatticeEquiv.surjective γ
  exact (congrArg₂ splitCharacter (planeTraceValue_extension θ c ℝ t.val.val x)
    (planeTraceValue_extension θ c Af t.val.val x)).trans (splitCharacter_diagonal _)

local notation "A" => ℝ ⊗[ℚ] D
local notation "F" => Af ⊗[ℚ] D
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space A := (planeCoefficientCoordinates (D := D) ℝ).symm.t2Space
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : SecondCountableTopology A :=
  (planeCoefficientCoordinates (D := D) ℝ).secondCountableTopology
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology
private local instance : IsTopologicalRing A := IsModuleTopology.isTopologicalRing ℝ A
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : LocallyCompactSpace A :=
  (planeCoefficientCoordinates (D := D) ℝ).isClosedEmbedding.locallyCompactSpace
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := D) Af).isClosedEmbedding.locallyCompactSpace
private local instance : MeasurableNeg Z := ⟨continuous_neg.measurable⟩
private local instance : MeasurableAdd Z :=
  ⟨fun _ => (continuous_const.add continuous_id).measurable,
    fun _ => (continuous_id.add continuous_const).measurable⟩

/-- Continuous change of variables for Fourier inversion of a phase. -/
def continuousPlaneRight (t : Dˣ) : Z ≃ₜ+ Z where
  toAddEquiv := adelicPlaneRight t
  continuous_toFun := by
    change Continuous fun x : Z => (planeRight (1 ⊗ₜ[ℚ] t.val) x.1, planeRight (1 ⊗ₜ[ℚ] t.val) x.2)
    unfold planeRight
    fun_prop
  continuous_invFun := by
    change Continuous fun x : Z =>
      (planeRight (1 ⊗ₜ[ℚ] (t⁻¹).val) x.1, planeRight (1 ⊗ₜ[ℚ] (t⁻¹).val) x.2)
    unfold planeRight
    fun_prop

theorem continuous_adelicPlanePhase (t : symmetricFrequency θ) :
    Continuous (adelicPlanePhase θ c t) :=
  continuous_splitCharacter ((continuous_planeTraceValue _ _ _).comp continuous_fst)
    ((continuous_planeTraceValue _ _ _).comp continuous_snd)

variable {d : ℕ} (e : Basis (Fin d) ℚ ((ι → D) × D × D))
local notation "μ₀" => planeHaar e
local notation "B" => adelicPlanePairing θ c
local notation "q" => adelicPlanePhase θ c

theorem measurePreserving_continuousPlaneRight (t : Dˣ) :
    MeasurePreserving (continuousPlaneRight t) μ₀ μ₀ := by
  obtain ⟨E,hE⟩ := adelicPlaneRight_permutes (ι := ι) t
  exact measurePreserving_of_latticePermutation μ₀ (isAddFundamentalDomain_planeDomain e)
    (planeHaar_planeDomain e) (continuousPlaneRight t) E hE

/-- The complete quadratic phase series, including the integral and evaluation
at zero, is invariant under Fourier transformation of a row Schwartz–Bruhat test. -/
theorem quadraticPhaseSeries_adelicPlane_fourier [IsSimpleRing D]
    (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
    (f : Z → ℂ) (hf : planeRowTest e f ∈ schwartzBruhat ℚ d) :
    quadraticPhaseSeries μ₀ q (phaseFourier μ₀ B f) = quadraticPhaseSeries μ₀ q f := by
  have : (μ₀).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ₀
  have : (μ₀).IsNegInvariant := IsAddHaarMeasure.isNegInvariant_of_regular μ₀
  have hi := isPlaneRowTest_of_schwartzBruhat e f hf
  obtain ⟨hF,hs⟩ := planeFourier_properties e θ c hc hu f hf
  refine quadraticPhaseSeries_fourier μ₀ B (planeVectorLattice ι D)
    (adelicPlanePairing_add_right θ c) (adelicPlanePairing_add_left θ c)
    (isAddFundamentalDomain_planeDomain e) f hi.2.1 hF (hasPhasePoisson_plane e θ c hc hu f hi hs)
    (planeHaar_planeDomain e) (adelicPlanePairing_lattice θ c) (adelicPlanePairing_separating θ c hc hu)
    ?_ (summable_planeVectorLattice e f hf) q (frequencyInversion θ) ?_ (adelicPlanePhase_lattice θ c) ?_
  · intro γ
    exact (continuous_subtype_val.comp ((continuous_adelicPlanePairing θ c).comp
      (continuous_const.prodMk continuous_id))).measurable
  · intro t
    exact (continuous_subtype_val.comp (continuous_adelicPlanePhase θ c t)).measurable
  · intro t
    exact ⟨(continuousPlaneRight t.val).toHomeomorph.toMeasurableEquiv,
      measurePreserving_continuousPlaneRight e t.val,map_add (adelicPlaneRight (ι := ι) t.val),
      adelicPlaneRight_permutes (ι := ι) t.val,adelicPlanePhase_add θ c t,adelicPlanePhase_inversion θ c t⟩

end Langlands.Global.WeilSiegel
