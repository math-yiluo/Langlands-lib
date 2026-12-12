import Langlands.Representation.Shahidi.EqualRankTargetSymmetry
import Langlands.Representation.Shahidi.EqualRankLowerCellConvergence
import Langlands.Representation.Conductor.PrincipalCongruenceBasisProof

/-! # The right symmetries of the actual swapped Jacquet truncation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory
open scoped Topology

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩

local notation "r" => n + 1
local notation "hr" => Nat.succ_pos n
local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "G₂" => GeneralLinear ((n + 1) + (n + 1)) F.Carrier
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) F.Carrier
local notation "w" => blockWeyl (n + 1) (n + 1) F.Carrier
local notation "D" => twoBlocks r r hr hr

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)
  (s : ℂ)

local notation "E" => PadicField.TopologicalData.shahidiSourceEval T hr hr s π₁ π₂
local notation "R" => PadicField.TopologicalData.shahidiSource T hr hr s π₁ π₂
local notation "Ev" => PadicField.TopologicalData.shahidiTargetEval T hr hr s π₁ π₂
local notation "V" => PiTensorProduct ℂ (pairCarrier V₁ V₂)
local notation "ρ" => pairRepresentation hr hr π₁ π₂

/-- The source vector and section have a common first-block principal
stabilizer. -/
def IsEqualRankSourceBlockFixed (j : ℕ) (v : V₁)
    (f : (T).ShahidiSourceSpace hr hr s π₁ π₂) : Prop :=
  ∀ k ∈ Conductor.principalLevelOpenSubgroup F.Carrier n j,
    π₁ k v = v ∧ ∀ g : G₂, E f (g * blockSum (k, 1)) = E f g

set_option maxHeartbeats 2300000 in
/-- Smoothness supplies a common principal level for the first vector and
the first-block action on the section. -/
theorem exists_equalRankSourceBlockFixed (hπ₁ : IsSmooth π₁)
    (v : V₁) (f : (T).ShahidiSourceSpace hr hr s π₁ π₂) :
    ∃ j : ℕ, 0 < j ∧ ∀ l : ℕ, j ≤ l → IsEqualRankSourceBlockFixed F n π₁ π₂ s l v f := by
  let := (T).generalLinearTopologicalGroup (r + r)
  obtain ⟨J₁, hJ₁⟩ := hπ₁ v
  obtain ⟨J₂, hJ₂⟩ := (T).isSmooth_shahidiSource hr hr s π₁ π₂ f
  let a : G → G₂ := fun k => blockSum (k, 1)
  have ha : Continuous a :=
    blockSumContinuous.continuous.comp (continuous_id.prodMk continuous_const)
  have ha₁ : a 1 = 1 := by
    change blockSum (1 : G × G) = 1
    exact map_one _
  have hU : (J₁ : Set G) ∩ a ⁻¹' (J₂ : Set G₂) ∈ 𝓝 (1 : G) :=
    (J₁.isOpen.inter (J₂.isOpen.preimage ha)).mem_nhds
      ⟨J₁.one_mem, show a 1 ∈ J₂ by rw [ha₁]; exact J₂.one_mem⟩
  obtain ⟨j, hj, hjU⟩ := Conductor.exists_pos_principalLevelOpenSubgroup_subset F.Carrier n hU
  refine ⟨j, hj, fun l hlj k hk => ?_⟩
  obtain ⟨hk₁, hk₂⟩ := hjU (Conductor.principalLevelSubgroup_antitone F.Carrier n hlj hk)
  refine ⟨hJ₁ ⟨k, hk₁⟩, fun g => ?_⟩
  have hh := congrArg (fun u => E u g) (hJ₂ ⟨a k, hk₂⟩)
  exact hh

set_option maxHeartbeats 4300000 in
set_option maxRecDepth 3500 in
/-- On the actual weak intertwiner of the Weyl-translated section, the
swapped truncation depends on the second linear form only through its
values on the vectors fixed by the right symmetries. -/
theorem equalRankSwappedTruncation_replaceFunctional
    (μI μJ : Measure Mat) [μI.IsAddHaarMeasure] [μJ.IsAddHaarMeasure]
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (f : (T).ShahidiSourceSpace hr hr s π₁ π₂)
    (A : G₂ → V) (hA : HasIntertwiningIntegral r r ρ μI (E (R w⁻¹ f)) A)
    (H : Subgroup G) (hdet : ∀ k ∈ H, (T).determinantNorm r k = 1)
    (hcol : ∀ k ∈ H, ∀ i, k.val i 0 = (1 : Mat) i 0)
    (hfix : ∀ k ∈ H, ∀ g : G₂, E f (g * blockSum (k, 1)) = E f g)
    (L : OpenAddSubgroup Mat) (hLc : IsCompact (L : Set Mat))
    (hL : ∀ k ∈ H, ∀ Y : Mat, Y * k.val ∈ L ↔ Y ∈ L)
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ ℓ₂' : V₂ →ₗ[ℂ] ℂ)
    (hℓ : ∀ v ∈ fixedVectors π₂ H, ℓ₂ v = ℓ₂' v) :
    (∫ Y in (L : Set Mat), swappedJacquetIntegrand n n ψ (pairFunctional ℓ₁ ℓ₂) A Y ∂μJ) =
      ∫ Y in (L : Set Mat), swappedJacquetIntegrand n n ψ (pairFunctional ℓ₁ ℓ₂') A Y ∂μJ := by
  let A₀ (g : G₂) := A (g * w⁻¹)
  have hw : w⁻¹ = w := inv_eq_of_mul_eq_one_right (blockWeyl_mul_self_equalRanks r)
  have he (g : G₂) : E (R w⁻¹ f) (g * w⁻¹) = E f g := by
    rw [PadicField.TopologicalData.shahidiSource_apply, hw, mul_assoc,
      blockWeyl_mul_self_equalRanks, mul_one]
  have hA₀ : HasIntertwiningIntegral r r ρ μI (E f) A₀ := by
    simpa only [he] using hA.rightTranslate w⁻¹
  let f' : (T).shahidiSourceDomain hr hr s π₁ π₂ μI :=
    ⟨f, mem_intertwiningDomain.mpr ⟨A₀, hA₀⟩⟩
  let hμ := (T).isModulusScaling_padic hr hr μI
  let A' := (T).shahidiIntertwining hr hr s π₁ π₂ hμ hπ₁ hπ₂ f'
  have hA' : HasIntertwiningIntegral r r ρ μI (E f) (fun g => pairFlip.symm (Ev A' g)) :=
    (T).hasIntegral_shahidiIntertwining hr hr s hμ hπ₁ hπ₂ f'
  let := (T).leviTopologicalGroup D
  have hco := (T).leviCompactOpenCofinal D
  have hρ := isSmooth_pairRepresentation hr hr hπ₁ hπ₂
  have hvalue (g : G₂) : A₀ g = pairFlip.symm (Ev A' g) :=
    congrFun (hA₀.unique hco hρ hA') g
  have hfix' (k : G) (hk : k ∈ H) (g : G₂) : Ev A' (g * blockSum (k, 1)) = Ev A' g := by
    apply pairFlip.symm.injective
    rw [← hvalue, ← hvalue]
    have h := hA₀.rightTranslate (blockSum (k, (1 : G)))
    simp only [hfix k hk] at h
    exact congrFun (h.unique hco hρ hA₀) g
  have hpoint (ℓ : V₂ →ₗ[ℂ] ℂ) (Y : Mat) :
      swappedJacquetIntegrand n n ψ (pairFunctional ℓ₁ ℓ) A Y =
        (equalRankCornerCharacter F n ψ).complex (-Y) * pairFunctional ℓ ℓ₁ (Ev A' (lower r r F.Carrier Y)) := by
    rw [swappedJacquetIntegrand_apply, blockWeyl_inv_mul_upper_equalRanks,
      upperJacquetKernel_eq_neg_corner, equalRankCornerCharacter_complex, Matrix.neg_apply]
    change _ * pairFunctional ℓ₁ ℓ (A₀ (lower r r F.Carrier Y)) = _
    rw [hvalue, pairFunctional_pairFlip_symm]
  simp_rw [hpoint]
  exact equalRankTargetLowerTruncation_replaceFunctional F n π₁ π₂ s μJ ψ
    ℓ₁ ℓ₂ ℓ₂' A' H hdet hcol hfix' L hLc hL hℓ

end Langlands.Shahidi
