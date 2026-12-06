import Langlands.Shimura.PEL.HarrisKottwitzNormOneMatrixTests
import Langlands.Shimura.Unitary.HarrisUnitaryCompactComparison
import Langlands.Shimura.Unitary.HarrisUnitaryDomainGeometry
import Langlands.Shimura.Unitary.HarrisUnitaryFactorCohomology
import Langlands.Shimura.Unitary.HarrisUnitaryCoefficientFactor

/-! # The signature unitary product and its Haar measure -/

noncomputable section

open MeasureTheory

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

variable (n : ℕ) {I : Type*} [DecidableEq I] (d : I)

local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "U₁" => ↥(HarrisUnitaryGroup n Unit ())
local notation "K" => harrisUnitaryCompact n I d
local notation "K₁" => harrisUnitaryCompact n Unit ()
local notation "pr" => harrisFactorProjection n d
local notation "inc" => harrisFactorInclusion n d

/-- The factors with positive definite signature are the kernel of projection to the
distinguished factor. -/
abbrev harrisMatrixCompactComplement : Subgroup U := harrisFactorComplement n d

local notation "J" => harrisMatrixCompactComplement n d

private theorem complement_coord (g : U) (hg : g ∈ J) : g.val.val d = 1 := by
  have h : pr g = 1 := MonoidHom.mem_ker.mp hg
  exact congrArg (fun a : U₁ => a.val.val ()) h

private theorem projection_inclusion (a : U₁) : pr (inc a) = a := by
  apply Subtype.ext
  apply Units.ext
  funext u
  change (Pi.mulSingle d (a.val.val ()) : I → Matrix (Fin n) (Fin n) ℂ) d = a.val.val u
  rw [Pi.mulSingle_eq_same]

theorem harrisMatrixCompactComplement_commute (a : U₁) (k : J) :
    inc a * (k : U) = (k : U) * inc a := by
  apply Subtype.ext
  apply Units.ext
  funext i
  change (Pi.mulSingle d (a.val.val ()) : I → Matrix (Fin n) (Fin n) ℂ) i * k.val.val.val i =
    k.val.val.val i * (Pi.mulSingle d (a.val.val ()) : I → Matrix (Fin n) (Fin n) ℂ) i
  by_cases hi : i = d
  · subst i
    rw [complement_coord n d k.val k.property, mul_one, one_mul]
  · rw [Pi.mulSingle_eq_of_ne hi, one_mul, mul_one]

private theorem continuous_projection : Continuous pr := by
  refine continuous_induced_rng.2 (Units.continuous_iff.mpr ⟨?_, ?_⟩)
  · exact continuous_pi fun _ => (continuous_apply d).comp
      (Units.continuous_val.comp continuous_subtype_val)
  · exact continuous_pi fun _ => (continuous_apply d).comp
      (Units.continuous_coe_inv.comp continuous_subtype_val)

theorem continuous_harrisMatrixFactorInclusion : Continuous inc := by
  refine continuous_induced_rng.2 (Units.continuous_iff.mpr ⟨?_, ?_⟩)
  · exact (continuous_mulSingle d).comp ((continuous_apply ()).comp
      (Units.continuous_val.comp continuous_subtype_val))
  · exact (continuous_mulSingle d).comp ((continuous_apply ()).comp
      (Units.continuous_coe_inv.comp continuous_subtype_val))

theorem harrisMatrixCompactComplement_le : J ≤ K := by
  intro g hg
  apply mem_harrisKInfinity_of_commute d
  change g.val.val d * signatureMatrix n (n - 1) = signatureMatrix n (n - 1) * g.val.val d
  rw [complement_coord n d g hg, one_mul, mul_one]

theorem compactSpace_harrisMatrixCompactComplement : CompactSpace J := by
  apply isCompact_iff_compactSpace.mp
  have hclosed : IsClosed (J : Set U) := isClosed_eq (continuous_projection n d) continuous_const
  exact (isCompact_harrisUnitaryCompact (n := n) (d := d)).of_isClosed_subset hclosed
    (harrisMatrixCompactComplement_le n d)

/-- Multiplication identifies the distinguished factor times the compact complement with the
signature unitary group. -/
def harrisMatrixUnitaryProductEquiv : U₁ × J ≃ₜ* U where
  toFun p := inc p.1 * (p.2 : U)
  invFun g := (pr g, ⟨(inc (pr g))⁻¹ * g, by
    change (inc (pr g))⁻¹ * g ∈ (pr).ker
    rw [MonoidHom.mem_ker, map_mul, map_inv, projection_inclusion, inv_mul_cancel]⟩)
  left_inv p := by
    have hp : pr (inc p.1 * (p.2 : U)) = p.1 := by
      rw [map_mul, projection_inclusion, MonoidHom.mem_ker.mp p.2.property, mul_one]
    refine Prod.ext hp (Subtype.ext ?_)
    change (inc (pr (inc p.1 * (p.2 : U))))⁻¹ * (inc p.1 * (p.2 : U)) = p.2
    rw [hp, inv_mul_cancel_left]
  right_inv g := mul_inv_cancel_left _ _
  map_mul' p q := by
    change inc (p.1 * q.1) * ((p.2 : U) * (q.2 : U)) = (inc p.1 * p.2) * (inc q.1 * q.2)
    rw [map_mul (inc)]
    have hcomm : Commute (inc q.1) (p.2 : U) := harrisMatrixCompactComplement_commute n d q.1 p.2
    exact hcomm.mul_mul_mul_comm _ _
  continuous_toFun := ((continuous_harrisMatrixFactorInclusion n d).comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    refine (continuous_projection n d).prodMk (continuous_induced_rng.2 ?_)
    change Continuous fun g : U => (inc (pr g))⁻¹ * g
    exact (((continuous_harrisMatrixFactorInclusion n d).comp (continuous_projection n d)).inv).mul
      continuous_id

local notation "e" => harrisMatrixUnitaryProductEquiv n d

theorem harrisMatrixFactorInclusion_mem : ∀ a ∈ K₁, inc a ∈ K := by
  intro a ha
  rw [harrisUnitaryCompact_eq] at ha ⊢
  exact (harrisFactorKInclusion n d ⟨a, ha⟩).property

/-- The product splitting also restricts to the finite-vector testing subgroup. -/
theorem harrisMatrixUnitaryProduct_factors (k : U) (hk : k ∈ K) :
    ∃ a ∈ K₁, ∃ c ∈ J, k = inc a * c := by
  let p := (e).symm k
  have ha : p.1 ∈ K₁ := by
    rw [harrisUnitaryCompact_eq] at hk ⊢
    exact (harrisFactorKProjection n d ⟨k, hk⟩).property
  exact ⟨p.1, ha, p.2, p.2.property, ((e).apply_symm_apply k).symm⟩

/-- The measure obtained by multiplying the two factors, with the Borel structures on the
matrix groups. -/
def harrisMatrixUnitaryProductMeasure (μ : Measure U₁) (ν : Measure J) : Measure U :=
  (μ.prod ν).map (e)

/-- In the signature matrix group, multiplying the distinguished-factor and
compact-complement Haar measures gives Haar measure. Its \(L^2\) test pulls
back to the product. -/
def HarrisMatrixUnitaryProductMeasureStatement : Prop :=
  ∀ (μ : Measure U₁) (ν : Measure J), μ.IsHaarMeasure → ν.IsHaarMeasure →
    (harrisMatrixUnitaryProductMeasure n d μ ν).IsHaarMeasure ∧
      ∀ f : U → ℂ, MemLp f 2 (harrisMatrixUnitaryProductMeasure n d μ ν) ↔
        MemLp (fun p : U₁ × J => f (inc p.1 * p.2)) 2 (μ.prod ν)

theorem harrisMatrixUnitaryProductMeasure_statement :
    HarrisMatrixUnitaryProductMeasureStatement n d := by
  intro μ ν hμ hν
  let : μ.IsHaarMeasure := hμ
  let : ν.IsHaarMeasure := hν
  let : CompactSpace J := compactSpace_harrisMatrixCompactComplement n d
  let : SecondCountableTopology (Unit → Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Unit → Fin n → Fin n → ℂ))
  let : SecondCountableTopology (Unit → Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology (Unit → Matrix (Fin n) (Fin n) ℂ)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  let : SecondCountableTopology U₁ := TopologicalSpace.Subtype.secondCountableTopology _
  refine ⟨(e).isHaarMeasure_map _, fun f => ?_⟩
  exact (e).toHomeomorph.toMeasurableEquiv.memLp_map_measure_iff

end Langlands.Shimura.KottwitzReal
