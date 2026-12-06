import Langlands.Representation.Exponents.TemperedIwasawaCoefficientBound
import Langlands.Representation.GodementJacquet.TensorCoefficients
import Langlands.Representation.NormalizedIntertwining.Basic
import Langlands.Representation.Category.Contragredient
import Langlands.Representation.Smooth.Transfer.GroupEquivalence

/-!
# Coefficients of tempered blocks on the block Levi subgroup

For tempered blocks `π_1, …, π_m` and `0 < ε ≤ 1/2`, every coefficient of
`embeddedInducing π 0`, the representation `π_1 ⊗ ⋯ ⊗ π_m` of the block diagonal subgroup
`M ⊆ GL_N(F)`, is bounded by a constant times the product over the blocks of
`q ^ (-(1/2 - ε) ∑_{a<b} (μ_a - μ_b))`, with `μ` the Iwasawa exponent of the block. See the
paired Markdown.
-/

noncomputable section

open scoped BigOperators

namespace Langlands.NormalizedIntertwining.TemperedStrict

open GeneralLinear PositiveSpherical

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance temperedLeviFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance temperedLeviFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance temperedLeviFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField

variable {ϖ : F.Carrierˣ} (hϖ : FML.ord F.Carrier (ϖ : F.Carrier) = 1) (ε : ℝ)

/-- The tempered majorant `g ↦ q ^ (-(1/2 - ε) ∑_{a<b} (μ_a - μ_b))` on `GL_n(F)`, with `μ` the
Iwasawa exponent of `g`; it is `1` in rank zero. -/
def blockMajorant : (n : ℕ) → GeneralLinear n F.Carrier → ℝ
  | 0, _ => 1
  | _ + 1, g => (LocalField.residueCardinality F.Carrier : ℝ) ^
      (-(1 / 2 - ε) * (CartanQuotient.degree (iwasawaExponent hϖ g) : ℝ))

theorem blockMajorant_nonneg : ∀ (n : ℕ) (g : GeneralLinear n F.Carrier),
    0 ≤ blockMajorant F hϖ ε n g
  | 0, _ => zero_le_one
  | _ + 1, _ => Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- **Tempered coefficients on `GL_n`.** Every coefficient of a tempered representation of
`GL_n(F)`, `n > 0`, is bounded by a constant times `blockMajorant`. -/
theorem exists_coefficient_le_blockMajorant {n : ℕ} (hn : 0 < n) {V : Type uV}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GeneralLinear n F.Carrier) V)
    (htemp : F.canonicalTopologicalData.IsTempered ρ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (v : V) (ℓ : SmoothDual ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g, ‖ℓ.1 (ρ g v)‖ ≤ C * blockMajorant F hϖ ε n g := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m => exact TemperedIwasawaBound.exists_coefficient_le F ρ htemp hϖ hε hε' v ℓ

variable {N : ℕ} (B : BlockShape N)

/-- The product of the block majorants of the diagonal blocks of `x ∈ M`. -/
def leviMajorant (x : B.leviSubgroup F.Carrier) : ℝ :=
  ∏ i, blockMajorant F hϖ ε (B.size i) ((B.leviEquiv F.Carrier).symm x i)

theorem leviMajorant_nonneg (x : B.leviSubgroup F.Carrier) : 0 ≤ leviMajorant F hϖ ε B x :=
  Finset.prod_nonneg fun _ _ => blockMajorant_nonneg F hϖ ε _ _

/-- At `s = 0` the twisted blocks act as the blocks themselves. -/
theorem twistedBlocks_zero_representation (π : Blocks.{uF, uV} F.canonicalTopologicalData B)
    (i : Fin B.length) :
    (twistedBlocks F.canonicalTopologicalData B π 0 i).representation = (π i).representation := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro w
  simp [twistedBlocks, Langlands.twist, F.canonicalTopologicalData.determinantComplexPower_zero]
  rfl

/-- **Coefficients of tempered blocks on the Levi.** If every block is tempered and
`0 < ε ≤ 1/2`, every coefficient of `embeddedInducing π 0` is bounded by a constant times
`leviMajorant`. -/
theorem exists_coefficient_le_leviMajorant
    (π : Blocks.{uF, uV} F.canonicalTopologicalData B)
    (htemp : ∀ i, F.canonicalTopologicalData.IsTempered (π i).representation)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (v : embeddedInducing F.canonicalTopologicalData B π 0)
    (ℓ : SmoothDual (embeddedInducing F.canonicalTopologicalData B π 0).representation) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : B.leviSubgroup F.Carrier,
      ‖ℓ.val ((embeddedInducing F.canonicalTopologicalData B π 0).representation x v)‖ ≤
        C * leviMajorant F hϖ ε B x := by
  classical
  let ρ' : ∀ i, Representation ℂ (GeneralLinear (B.size i) F.Carrier)
      (twistedBlocks F.canonicalTopologicalData B π 0 i) :=
    fun i => (twistedBlocks F.canonicalTopologicalData B π 0 i).representation
  have htemp' : ∀ i, F.canonicalTopologicalData.IsTempered (ρ' i) := fun i => by
    change F.canonicalTopologicalData.IsTempered
      (twistedBlocks F.canonicalTopologicalData B π 0 i).representation
    rw [twistedBlocks_zero_representation F B π i]
    exact htemp i
  have hadm : ∀ i, IsAdmissible (ρ' i) := fun i => (htemp' i).isAdmissible
  have hcof : ∀ i (K : OpenSubgroup (GeneralLinear (B.size i) F.Carrier)),
      ∃ L : OpenSubgroup (GeneralLinear (B.size i) F.Carrier),
        IsCompact (L : Set (GeneralLinear (B.size i) F.Carrier)) ∧ L ≤ K :=
    fun i => compactOpen_cofinal F F.canonicalTopologicalData (B.size i)
  -- Functions bounded by a multiple of the product majorant.
  let S : Submodule ℂ ((∀ i, GeneralLinear (B.size i) F.Carrier) → ℂ) :=
    { carrier := {f | ∃ C : ℝ, ∀ g, ‖f g‖ ≤ C * ∏ i, blockMajorant F hϖ ε (B.size i) (g i)}
      zero_mem' := ⟨0, fun g => by simp⟩
      add_mem' := by
        rintro f₁ f₂ ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
        refine ⟨C₁ + C₂, fun g => (norm_add_le _ _).trans ?_⟩
        rw [add_mul]
        exact add_le_add (h₁ g) (h₂ g)
      smul_mem' := by
        rintro c f ⟨C, h⟩
        refine ⟨‖c‖ * C, fun g => ?_⟩
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h g) (norm_nonneg c) }
  have hgen : GodementJacquet.productCoefficientGenerators ρ' ⊆ S := by
    rintro f ⟨ℓ', v', rfl⟩
    have hb := fun i => exists_coefficient_le_blockMajorant F hϖ (B.positive i) (ρ' i)
      (htemp' i) hε hε' (v' i) (ℓ' i)
    choose C hC hCb using hb
    refine ⟨∏ i, C i, fun g => ?_⟩
    rw [norm_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hCb i (g i)
  -- The coefficient of the external tensor.
  let e := (B.leviEquivContinuous F.Carrier).symm
  let φ : SmoothDual (FiniteTensor.external ρ') :=
    ⟨ℓ.val, (isSmoothVector_dual_comp_continuousMulEquiv_iff (FiniteTensor.external ρ') e
      ℓ.val).mp ℓ.2⟩
  have hmem := GodementJacquet.matrixCoefficient_external_mem_product_span ρ' hadm hcof φ v
  obtain ⟨C₀, hC₀⟩ := (Submodule.span_le.mpr hgen) hmem
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x => ?_⟩
  have h1 := hC₀ (e x)
  have h2 : matrixCoefficient (FiniteTensor.external ρ')
      (smoothDualPairing (FiniteTensor.external ρ') φ) v (e x) =
      ℓ.val ((embeddedInducing F.canonicalTopologicalData B π 0).representation x v) := rfl
  rw [h2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
  exact leviMajorant_nonneg F hϖ ε B x

end Langlands.NormalizedIntertwining.TemperedStrict
