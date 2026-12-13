import Langlands.Representation.Shahidi.AdjacentForwardAverage
import Langlands.Representation.Shahidi.JacquetTruncationSymmetry

/-! # The dual corank-one integral of an averaged translate -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration RankinSelberg Whittaker
open RankinSelberg.UniformRankOneTwist

universe uF

section Compact

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [MeasurableSpace Y]

/-- The submodule of actual integrable functions used for pointwise averaging. -/
def integrableAverageSpace (ν : Measure Y) : Submodule ℂ (Y → ℂ) :=
    { carrier := {g | Integrable g ν}
      zero_mem' := integrable_zero _ _ _
      add_mem' := fun {_ _} a b => Integrable.add a b
      smul_mem' := fun c _ a => Integrable.smul c a }

/-- A compact open average of a locally constant family of integrable
functions commutes with integration, including integrability of the average. -/
theorem integrable_compactOpen_average (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (ν : Measure Y) {P : Set X} (hc : IsCompact P) (ho : IsOpen P)
    (f : X → Y → ℂ) (hf : IsLocallyConstant f) (hi : ∀ x, Integrable (f x) ν) :
    Integrable (fun y => ∫ x in P, f x y ∂μ) ν ∧
      (∫ y, (∫ x in P, f x y ∂μ) ∂ν) = ∫ x in P, (∫ y, f x y ∂ν) ∂μ := by
  let M := integrableAverageSpace ν
  let F : X → M := fun x => ⟨f x, hi x⟩
  have hF : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_eventually_eq] at hf ⊢
    intro x
    filter_upwards [hf x] with z hz
    exact Subtype.ext hz
  let I : M →ₗ[ℂ] ℂ :=
    { toFun := fun g => ∫ y, g.val y ∂ν
      map_add' := fun g h => integral_add (f := g.val) (g := h.val) g.property h.property
      map_smul' := fun c g => integral_smul c g.val }
  let v := jacquetTruncationVector μ hc ho F hF
  have hv : (fun y => ∫ x in P, f x y ∂μ) = v.val := by
    funext y
    exact (linear_jacquetTruncationVector μ hc ho F hF ((LinearMap.proj y).comp M.subtype)).symm
  rw [hv]
  exact ⟨v.property, linear_jacquetTruncationVector μ hc ho F hF I⟩

end Compact

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (m : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance matrixBorel : BorelSpace (Matrix (Fin (m + 1)) (Fin 1) F.Carrier) :=
  inferInstanceAs (BorelSpace (Fin (m + 1) → Fin 1 → F.Carrier))

local notation "r" => (m + 1)
local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "XMat" => Matrix (Fin (m + 1)) (Fin 1) F.Carrier
local notation "Q" => LeftUnipotentQuotient m F.Carrier
local notation "abv" => normalizedAbsoluteValue T

local notation "G₂" => GeneralLinear (m + 1 + 1) F.Carrier
variable (ψ : UnitaryAdditiveCharacter F.Carrier) (W : WhittakerFunctions ψ (m + 1))

local notation "u" => upper (m + 1) 1 F.Carrier
local notation "τ" => translateWhittaker ψ (m + 1) W

theorem locallyConstant_adjacentTranslate (J : OpenSubgroup G₂)
    (hJ : ∀ (g : G₂) (k : J), W.val (g * k.val) = W.val g) :
    IsLocallyConstant (fun X : XMat => τ (u X)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro X
  have hc : Continuous (fun Y : XMat => u (Y - X)) :=
    (continuous_upper r 1 F.Carrier).comp (continuous_id.sub continuous_const)
  have hx : u (X - X) ∈ J := by simp
  filter_upwards [(J.isOpen.preimage hc).mem_nhds hx] with Y hY
  apply Subtype.ext
  funext g
  have he : g * u X * u (Y - X) = g * u Y := by rw [mul_assoc, ← upper_add, add_sub_cancel]
  have hw := hJ (g * u X) ⟨_, hY⟩
  change W.val (g * u X * u (Y - X)) = _ at hw
  rw [he] at hw
  exact hw

variable (μ : AdditiveHaarMeasure F.Carrier) (j : ℕ)
local notation "P" => adjacentColumnBox F m ψ
local notation "μX" => rectangularMeasure μ r 1
local notation "A" => adjacentWhittakerAverage F m ψ W μ j
local notation "D" => firstDualFunction ψ (m + 1)

/-- The first dual function of the phased average gives the same phased
average of the dual integrals. The translations act before dualization. -/
theorem adjacentWhittakerAverage_dual (J : OpenSubgroup G₂)
    (hJ : ∀ (g : G₂) (k : J), W.val (g * k.val) = W.val g)
    [MeasurableSpace (LeftUnipotentQuotient m F.Carrier)] (ν : Measure Q)
    (W' : InverseWhittakerFunctions (ψ.scale (-1)) m) (s : ℂ)
    (hi : ∀ X, CorankOneConverges (ψ.scale (-1)) abv ν (D (τ (u X))) W' s) :
    CorankOneConverges (ψ.scale (-1)) abv ν (D A) W' s ∧
      corankOneIntegral (ψ.scale (-1)) abv ν (D A) W' s =
        ∫ X in (P j : Set XMat), ψ.complex (-(X (Fin.last m) 0)) *
          corankOneIntegral (ψ.scale (-1)) abv ν (D (τ (u X))) W' s ∂μX := by
  let χ (X : XMat) := ψ.complex (-(X (Fin.last m) 0))
  let Z (V : WhittakerFunctions ψ r) := corankOneIntegrand (ψ.scale (-1)) abv (D V) W' s
  let f (X : XMat) (q : Q) := χ X * Z (τ (u X)) q
  have he : Continuous (fun X : XMat => X (Fin.last m) (0 : Fin 1)) :=
    (continuous_apply (0 : Fin 1)).comp (continuous_apply (Fin.last m))
  have hχ : IsLocallyConstant χ :=
    (isLocallyConstant_of_continuous_addChar ψ.complex ψ.continuous_complex).comp_continuous
      he.neg
  have hf : IsLocallyConstant f := hχ.comp₂
    ((locallyConstant_adjacentTranslate F m ψ W J hJ).comp Z) (fun c z q => c * z q)
  have hi' (X : XMat) : Integrable (f X) ν := Integrable.const_mul (hi X) (χ X)
  have hc : IsCompact (P j : Set XMat) := jacquetMatrixLattice_isCompact F r 1 _
  have hav : Z A = fun q => ∫ X in (P j : Set XMat), f X q ∂μX := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      simp only [f, Z, corankOneIntegrand_mk, firstDualFunction_apply, translateWhittaker_apply,
        ← mul_assoc, integral_mul_const]
      rfl
  have h := integrable_compactOpen_average μX ν hc (P j).isOpen f hf hi'
  rw [← hav] at h
  refine ⟨h.1, h.2.trans ?_⟩
  apply integral_congr_ae
  filter_upwards with X
  exact integral_const_mul (χ X) (Z (τ (u X)))

/-- The averaged function stays in the same coefficient model. -/
theorem adjacentWhittakerAverage_mem (J : OpenSubgroup G₂)
    (hJ : ∀ (g : G₂) (k : J), W.val (g * k.val) = W.val g)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G₂ V)
    (ℓ : glFunctionals ψ r π) (hw : W ∈ (coefficientModel π ℓ).toSubmodule) :
    A ∈ (coefficientModel π ℓ).toSubmodule := by
  let M := (coefficientModel π ℓ).toSubmodule
  let χ (X : XMat) := ψ.complex (-(X (Fin.last m) 0))
  let t (X : XMat) : M := ⟨τ (u X), (coefficientModel π ℓ).apply_mem_toSubmodule (u X) hw⟩
  have ht : IsLocallyConstant t := by
    have hl := locallyConstant_adjacentTranslate F m ψ W J hJ
    rw [IsLocallyConstant.iff_eventually_eq] at hl ⊢
    intro X
    filter_upwards [hl X] with Y hY
    exact Subtype.ext hY
  have he : Continuous (fun X : XMat => X (Fin.last m) (0 : Fin 1)) :=
    (continuous_apply (0 : Fin 1)).comp (continuous_apply (Fin.last m))
  have hχ : IsLocallyConstant χ :=
    (isLocallyConstant_of_continuous_addChar ψ.complex ψ.continuous_complex).comp_continuous he.neg
  let f (X : XMat) := χ X • t X
  have hf : IsLocallyConstant f := hχ.comp₂ ht (· • ·)
  have hc : IsCompact (P j : Set XMat) := jacquetMatrixLattice_isCompact F r 1 _
  let v := jacquetTruncationVector μX hc (P j).isOpen f hf
  have hv : v.val = A := by
    apply Subtype.ext
    funext g
    let L : M →ₗ[ℂ] ℂ :=
      { toFun := fun z => z.val.val g
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact linear_jacquetTruncationVector μX hc (P j).isOpen f hf L
  rw [← hv]
  exact v.property

end Langlands.Shahidi
