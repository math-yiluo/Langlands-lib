import Langlands.HarmonicAnalysis.AdditiveCharacterExists
import Langlands.HarmonicAnalysis.PadicRectangularHaarScalingProof
import Langlands.Representation.Conductor.PrincipalCongruenceBasisProof
import Langlands.Representation.Induction.CompactQuotientProof
import Langlands.Representation.Shahidi.IntertwiningPadic
import Langlands.Representation.Shahidi.JacquetTensorContraction
import Langlands.Representation.Shahidi.JacquetTruncationSymmetry

/-! # Fixed vectors in the adjacent-rank target truncation -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory
open scoped TensorProduct Topology

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (m : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier := (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩

local notation "r" => m + 1
local notation "b" => (1 + m) + 1
local notation "hr" => Nat.succ_pos m
local notation "hb" => Nat.succ_pos (1 + m)
local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "H" => GeneralLinear ((1 + m) + 1) F.Carrier
local notation "G₂" => GeneralLinear ((m + 1) + ((1 + m) + 1)) F.Carrier
local notation "Mat" => Matrix (Fin (m + 1)) (Fin ((1 + m) + 1)) F.Carrier
local notation "IMat" => Matrix (Fin ((1 + m) + 1)) (Fin (m + 1)) F.Carrier
local notation "D" => twoBlocks b r hb hr
local notation "w" => blockWeyl r b F.Carrier

private local instance matrixBorel (i j : ℕ) : BorelSpace (Matrix (Fin i) (Fin j) F.Carrier) :=
  inferInstanceAs (BorelSpace (Fin i → Fin j → F.Carrier))

/-- The diagonal embedding of the first factor in the target order. -/
def adjacentTargetBlock (k : G) : G₂ := swapRank r b F.Carrier (blockSum ((1 : H), k))

/-- The diagonal block acting on the untranslated source section. -/
def adjacentSourceBlock (k : G) : G₂ := w * blockSum (k, (1 : H)) * w⁻¹

/-- The target chart after undoing the source right translation. -/
def adjacentTargetChart (Y : Mat) : G₂ := w⁻¹ * upper r b F.Carrier Y * w⁻¹

private theorem adjacentTargetBlock_eq (k : G) :
    adjacentTargetBlock F m k = w⁻¹ * blockSum (k, (1 : H)) * w := by
  calc
    adjacentTargetBlock F m k =
        w⁻¹ * (w * swapRank r b F.Carrier (blockSum ((1 : H), k)) * w⁻¹) * w := by
      simp [adjacentTargetBlock, mul_assoc]
    _ = _ := by rw [blockWeyl_conjugate_blockSum]

private theorem adjacentTargetChart_mul (k : G) (Y : Mat) :
    adjacentTargetChart F m (k.val * Y) * adjacentSourceBlock F m k =
      adjacentTargetBlock F m k * adjacentTargetChart F m Y := by
  have he := upper_mul_blockSum b r (k.val * Y) k (1 : H)
  rw [← Matrix.mul_assoc, show (k⁻¹).val * k.val = 1 from k.inv_val, Matrix.one_mul, Units.val_one, Matrix.mul_one] at he
  simpa only [adjacentTargetBlock_eq, adjacentSourceBlock, adjacentTargetChart, mul_assoc,
    inv_mul_cancel_left, mul_inv_cancel_left] using congrArg (fun g : G₂ => w⁻¹ * g * w⁻¹) he

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear ((1 + m) + 1) F.Carrier) V₂)
  (s : ℂ)

local notation "E" => PadicField.TopologicalData.shahidiSourceEval T hr hb s π₁ π₂
local notation "R" => PadicField.TopologicalData.shahidiSource T hr hb s π₁ π₂
local notation "Ev" => PadicField.TopologicalData.shahidiTargetEval T hr hb s π₁ π₂

/-- The source vector and the section have a common first-factor principal level.
The right action on the section is conjugated before applying the Weyl translation. -/
def IsAdjacentSourceBlockFixed (j : ℕ) (v : V₁)
    (f : (T).ShahidiSourceSpace hr hb s π₁ π₂) : Prop :=
  ∀ k ∈ Conductor.principalLevelSubgroup F.Carrier m j,
    π₁ k v = v ∧ ∀ g : G₂, E f (g * adjacentSourceBlock F m k) = E f g

set_option maxHeartbeats 2300000 in
/-- A common principal level follows from smoothness of the vector and section. -/
theorem exists_adjacentSourceBlockFixed (hπ₁ : IsSmooth π₁)
    (v : V₁) (f : (T).ShahidiSourceSpace hr hb s π₁ π₂) :
    ∃ j : ℕ, 0 < j ∧ ∀ l : ℕ, j ≤ l → IsAdjacentSourceBlockFixed F m π₁ π₂ s l v f := by
  let := (T).generalLinearTopologicalGroup (r + b)
  obtain ⟨J₁, hJ₁⟩ := hπ₁ v
  obtain ⟨J₂, hJ₂⟩ := (T).isSmooth_shahidiSource hr hb s π₁ π₂ f
  have ha : Continuous (adjacentSourceBlock F m) :=
    (continuous_const.mul (blockSumContinuous.continuous.comp
      (continuous_id.prodMk continuous_const))).mul continuous_const
  have ha₁ : adjacentSourceBlock F m 1 = 1 := by
    unfold adjacentSourceBlock
    rw [show blockSum ((1 : G), (1 : H)) = 1 from map_one _, mul_one, mul_inv_cancel]
  have hU : (J₁ : Set G) ∩ adjacentSourceBlock F m ⁻¹' (J₂ : Set G₂) ∈ 𝓝 (1 : G) :=
    (J₁.isOpen.inter (J₂.isOpen.preimage ha)).mem_nhds
      ⟨J₁.one_mem, show adjacentSourceBlock F m 1 ∈ J₂ by rw [ha₁]; exact J₂.one_mem⟩
  obtain ⟨j, hj, hjU⟩ := Conductor.exists_pos_principalLevelOpenSubgroup_subset F.Carrier m hU
  refine ⟨j, hj, fun l hlj k hk => ?_⟩
  obtain ⟨hk₁, hk₂⟩ := hjU (Conductor.principalLevelSubgroup_antitone F.Carrier m hlj hk)
  refine ⟨hJ₁ ⟨k, hk₁⟩, fun g => ?_⟩
  exact congrArg (fun u => E u g) (hJ₂ ⟨adjacentSourceBlock F m k, hk₂⟩)

set_option maxHeartbeats 2100000 in
private theorem adjacentTarget_contractLeft_blockTensor
    (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (g : (D).Levi F.Carrier) (k : G)
    (hg₀ : @Eq H (g 0) 1) (hg₁ : @Eq G (g 1) k) (x : PiTensorProduct ℂ (pairCarrier V₂ V₁)) :
    pairTensorContractLeft ℓ₂ ((D).blockTensor (pairFamily π₂ π₁) g x) =
      π₁ k (pairTensorContractLeft ℓ₂ x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    let v₀ : V₂ := v 0
    let v₁ : V₁ := v 1
    have he : PiTensorProduct.tprod ℂ v = pairTensor v₀ v₁ := by
      unfold pairTensor
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [he, map_smul, blockTensor_pairTensor hb hr, hg₀, hg₁]
    simp only [map_smul, pairTensorContractLeft_pairTensor, map_one, Module.End.one_apply]
  | add v z hv hz => simp only [map_add, hv, hz]

set_option maxHeartbeats 3100000 in
set_option maxRecDepth 3000 in
private theorem adjacentTarget_eval_covariant
    (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (A : (T).ShahidiTargetSpace hr hb s π₁ π₂)
    (k : G) (hk : (T).determinantNorm r k = 1)
    (hfix : ∀ g : G₂, Ev A (g * adjacentSourceBlock F m k) = Ev A g) (Y : Mat) :
    pairTensorContractLeft ℓ₂ (Ev A (adjacentTargetChart F m (k.val * Y))) =
      π₁ k (pairTensorContractLeft ℓ₂ (Ev A (adjacentTargetChart F m Y))) := by
  let g := (twoBlockLeviEquiv hb hr F.Carrier).symm ((1 : H), k)
  let q := (D).leviInParabolic F.Carrier g
  have hq : (q : GeneralLinear (b + r) F.Carrier) = blockSum ((1 : H), k) := by
    rw [BlockShape.leviInParabolic_val, twoBlocks_leviEmbedding]
    rfl
  have hproj : (D).leviProjection F.Carrier q = g := by simp [q]
  have hq' : swapRank r b F.Carrier (q : GeneralLinear (b + r) F.Carrier) = adjacentTargetBlock F m k := by
    rw [hq]
    rfl
  have hd : (T).normalizedAbs k.val.det = 1 := by
    change (((T).determinantNorm r k : NNReal) : ℝ) = 1
    rw [hk]
    rfl
  have hC := (T).shahidiTarget_covariant_swapRank hr hb s π₁ π₂ A q (adjacentTargetChart F m Y)
  rw [hq', hproj] at hC
  have h₁ : (T).normalizedAbs 1 = 1 := map_one (T).shahidiAbsoluteValue
  have hg₀ : (g 0 : H) = 1 := rfl
  have hg₁ : (g 1 : G) = k := rfl
  change Ev A (adjacentTargetBlock F m k * adjacentTargetChart F m Y) =
    (((T).normalizedAbs (g 0 : H).val.det : ℂ) ^ ((((r : ℕ) : ℂ) - s) / 2) *
      ((T).normalizedAbs (g 1 : G).val.det : ℂ) ^ ((s - ((b : ℕ) : ℂ)) / 2)) • _ at hC
  rw [hg₀, hg₁] at hC
  change Ev A (adjacentTargetBlock F m k * adjacentTargetChart F m Y) =
    (((T).normalizedAbs (1 : Matrix (Fin b) (Fin b) F.Carrier).det : ℂ) ^ ((((r : ℕ) : ℂ) - s) / 2) *
      ((T).normalizedAbs k.val.det : ℂ) ^ ((s - ((b : ℕ) : ℂ)) / 2)) • _ at hC
  rw [hd, Matrix.det_one, h₁] at hC
  simp only [Complex.ofReal_one, Complex.one_cpow, mul_one, one_smul] at hC
  rw [← hfix (adjacentTargetChart F m (k.val * Y)), adjacentTargetChart_mul, hC]
  exact adjacentTarget_contractLeft_blockTensor F m π₁ π₂ ℓ₂ g k rfl rfl _

set_option maxHeartbeats 3400000 in
/-- Integration gives the same scalar for two first-block functionals that agree
on the vectors fixed by the determinant-one-norm last-row symmetries. -/
theorem adjacentTargetTruncation_replaceFunctional
    (μ : Measure Mat) [μ.IsAddHaarMeasure] (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (ℓ₁ ℓ₁' : V₁ →ₗ[ℂ] ℂ)
    (A : (T).ShahidiTargetSpace hr hb s π₁ π₂)
    (K : Subgroup G) (hdet : ∀ k ∈ K, (T).determinantNorm r k = 1)
    (hrow : ∀ k ∈ K, ∀ i, k.val (Fin.last m) i = (1 : Matrix (Fin r) (Fin r) F.Carrier) (Fin.last m) i)
    (hfix : ∀ k ∈ K, ∀ g : G₂, Ev A (g * adjacentSourceBlock F m k) = Ev A g)
    (L : OpenAddSubgroup Mat) (hLc : IsCompact (L : Set Mat))
    (hL : ∀ k ∈ K, ∀ Y : Mat, k.val * Y ∈ L ↔ Y ∈ L)
    (hℓ : ∀ v ∈ fixedVectors π₁ K, ℓ₁ v = ℓ₁' v) :
    (∫ Y in (L : Set Mat), upperJacquetKernel m (1 + m) ψ Y *
      pairFunctional ℓ₂ ℓ₁ (Ev A (adjacentTargetChart F m Y)) ∂μ) =
    ∫ Y in (L : Set Mat), upperJacquetKernel m (1 + m) ψ Y *
      pairFunctional ℓ₂ ℓ₁' (Ev A (adjacentTargetChart F m Y)) ∂μ := by
  let v (Y : Mat) := upperJacquetKernel m (1 + m) ψ Y •
    pairTensorContractLeft ℓ₂ (Ev A (adjacentTargetChart F m Y))
  let a (k : G) (Y : Mat) := k.val * Y
  let := (T).generalLinearTopologicalGroup (r + b)
  have hv : IsLocallyConstant v := by
    have hψ := isLocallyConstant_of_continuous_addChar ψ.complex ψ.continuous_complex
    have hentry : Continuous (fun Y : Mat => Y (Fin.last m) 0) :=
      (continuous_apply 0).comp (continuous_apply (Fin.last m))
    have hchart : Continuous (adjacentTargetChart F m) :=
      (continuous_const.mul (continuous_upper r b F.Carrier)).mul continuous_const
    have hA : IsLocallyConstant (Ev A) := Induction.eval_isLocallyConstant _ _ A
    have h := (hψ.comp_continuous hentry.neg).comp₂
      ((hA.comp_continuous hchart).comp (pairTensorContractLeft ℓ₂)) (· • ·)
    simpa only [v, upperJacquetKernel_eq_neg_corner, Function.comp_apply, Pi.neg_apply] using h
  have hpres (k : G) (hk : k ∈ K) : MeasurePreserving (a k) μ μ := by
    refine ⟨(continuous_const.matrix_mul continuous_id).measurable, ?_⟩
    have hm := padicRectangularHaarScaling F T r b μ k (1 : H)
    rw [map_one, hdet k hk] at hm
    simpa only [inv_one, Units.val_one, Matrix.mul_one, one_pow, div_one, one_smul] using hm
  have hpre (k : G) (hk : k ∈ K) : a k ⁻¹' (L : Set Mat) = L :=
    Set.ext (hL k hk)
  have hcov (k : G) (hk : k ∈ K) (Y : Mat) : π₁ k (v Y) = v (a k Y) := by
    have hY : (k.val * Y) (Fin.last m) 0 = Y (Fin.last m) 0 := by
      conv_rhs => rw [← Matrix.one_mul Y]
      simp only [Matrix.mul_apply, hrow k hk]
    dsimp only [v, a]
    rw [map_smul, adjacentTarget_eval_covariant F m π₁ π₂ s ℓ₂ A k (hdet k hk) (hfix k hk) Y,
      upperJacquetKernel_eq_neg_corner, upperJacquetKernel_eq_neg_corner, hY]
  have he := jacquetTruncation_eq_of_agreesOnFixedVectors μ hLc L.isOpen v hv π₁
    K a hpres hpre hcov ℓ₁ ℓ₁' hℓ
  simpa only [v, map_smul, smul_eq_mul, pairFunctional_eq_contractLeft] using he

set_option maxHeartbeats 4300000 in
set_option maxRecDepth 3800 in
/-- The first-block replacement applies to the actual weak intertwining integral
in the swapped Jacquet truncation. -/
theorem adjacentSwappedTruncation_replaceFunctional
    (μI : Measure IMat) (μJ : Measure Mat) [μI.IsAddHaarMeasure] [μJ.IsAddHaarMeasure]
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (f : (T).ShahidiSourceSpace hr hb s π₁ π₂)
    (A : G₂ → PiTensorProduct ℂ (pairCarrier V₁ V₂))
    (hA : HasIntertwiningIntegral r b (pairRepresentation hr hb π₁ π₂) μI (E (R w⁻¹ f)) A)
    (K : Subgroup G) (hdet : ∀ k ∈ K, (T).determinantNorm r k = 1)
    (hrow : ∀ k ∈ K, ∀ i, k.val (Fin.last m) i = (1 : Matrix (Fin r) (Fin r) F.Carrier) (Fin.last m) i)
    (hfix : ∀ k ∈ K, ∀ g : G₂, E f (g * adjacentSourceBlock F m k) = E f g)
    (L : OpenAddSubgroup Mat) (hLc : IsCompact (L : Set Mat))
    (hL : ∀ k ∈ K, ∀ Y : Mat, k.val * Y ∈ L ↔ Y ∈ L)
    (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (ℓ₁ ℓ₁' : V₁ →ₗ[ℂ] ℂ)
    (hℓ : ∀ v ∈ fixedVectors π₁ K, ℓ₁ v = ℓ₁' v) :
    (∫ Y in (L : Set Mat), swappedJacquetIntegrand m (1 + m) ψ (pairFunctional ℓ₁ ℓ₂) A Y ∂μJ) =
      ∫ Y in (L : Set Mat), swappedJacquetIntegrand m (1 + m) ψ (pairFunctional ℓ₁' ℓ₂) A Y ∂μJ := by
  let A₀ (g : G₂) := A (g * w)
  have he (g : G₂) : E (R w⁻¹ f) (g * w) = E f g := by
    rw [PadicField.TopologicalData.shahidiSource_apply, mul_assoc, mul_inv_cancel, mul_one]
  have hA₀ : HasIntertwiningIntegral r b (pairRepresentation hr hb π₁ π₂) μI (E f) A₀ := by
    simpa only [he] using hA.rightTranslate w
  let f' : (T).shahidiSourceDomain hr hb s π₁ π₂ μI :=
    ⟨f, mem_intertwiningDomain.mpr ⟨A₀, hA₀⟩⟩
  let hμ := (T).isModulusScaling_padic hr hb μI
  let A' := (T).shahidiIntertwining hr hb s π₁ π₂ hμ hπ₁ hπ₂ f'
  have hA' : HasIntertwiningIntegral r b (pairRepresentation hr hb π₁ π₂) μI (E f)
      (fun g => pairFlip.symm (Ev A' g)) := (T).hasIntegral_shahidiIntertwining hr hb s hμ hπ₁ hπ₂ f'
  let := (T).leviTopologicalGroup (twoBlocks r b hr hb)
  have hco := (T).leviCompactOpenCofinal (twoBlocks r b hr hb)
  have hρ := isSmooth_pairRepresentation hr hb hπ₁ hπ₂
  have hvalue (g : G₂) : A₀ g = pairFlip.symm (Ev A' g) :=
    congrFun (hA₀.unique hco hρ hA') g
  have hfix' (k : G) (hk : k ∈ K) (g : G₂) : Ev A' (g * adjacentSourceBlock F m k) = Ev A' g := by
    apply pairFlip.symm.injective
    rw [← hvalue, ← hvalue]
    have h := hA₀.rightTranslate (adjacentSourceBlock F m k)
    simp only [hfix k hk] at h
    exact congrFun (h.unique hco hρ hA₀) g
  have hpoint (ℓ : V₁ →ₗ[ℂ] ℂ) (Y : Mat) :
      swappedJacquetIntegrand m (1 + m) ψ (pairFunctional ℓ ℓ₂) A Y =
        upperJacquetKernel m (1 + m) ψ Y *
          pairFunctional ℓ₂ ℓ (Ev A' (adjacentTargetChart F m Y)) := by
    have hy : A ((w : G₂)⁻¹ * upper r b F.Carrier Y) = A₀ (adjacentTargetChart F m Y) := by
      simp only [A₀, adjacentTargetChart, mul_assoc, inv_mul_cancel, mul_one]
    rw [swappedJacquetIntegrand_apply]
    change _ * pairFunctional ℓ ℓ₂ (A (w⁻¹ * upper r b F.Carrier Y)) = _
    rw [hy, hvalue, pairFunctional_pairFlip_symm]
  simp_rw [hpoint]
  exact adjacentTargetTruncation_replaceFunctional F m π₁ π₂ s μJ ψ ℓ₂ ℓ₁ ℓ₁'
    A' K hdet hrow hfix' L hLc hL hℓ

end Langlands.Shahidi
