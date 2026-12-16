import Langlands.Shimura.PEL.HarrisKottwitzChangeSimilarity
import Langlands.Shimura.PEL.HarrisKottwitzRegularStableFibre
import Langlands.Shimura.PEL.HarrisKottwitzRegularAdelicHasseFibre

/-! # Gram relations for changes of virtual polarization -/

noncomputable section

open NumberField Langlands.CentralSimple Langlands.Global
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzGlobal
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.PEL.KottwitzPointCount

section Gram

variable {R B : Type} [CommRing R] [Ring B] [Algebra R B]

/-- Scalar times a left Gram factor from the unit centralizer. -/
def GramRelated (τ : AlgebraInvolution R B) (g : τ.similitudes) (x y : Bˣ) : Prop :=
  ∃ (c : Rˣ) (z : Bˣ), Commute z (τ.underlyingUnit g) ∧
    y = scalarUnits c * (x * τ.leftGram z)

namespace GramRelated

variable {τ : AlgebraInvolution R B} {g : τ.similitudes} {x y w : Bˣ}

theorem mul_left (m : Bˣ) (h : GramRelated τ g x y) : GramRelated τ g (m * x) (m * y) := by
  obtain ⟨c, z, hz, rfl⟩ := h
  exact ⟨c, z, hz, by rw [← mul_assoc, ← (scalarUnits_commute c m).eq, mul_assoc, mul_assoc]⟩

theorem mul_left_iff (m : Bˣ) : GramRelated τ g (m * x) (m * y) ↔ GramRelated τ g x y :=
  ⟨fun h => by simpa only [inv_mul_cancel_left] using h.mul_left m⁻¹, mul_left m⟩

theorem adjoint_commute {z : Bˣ} (hz : Commute z (τ.underlyingUnit g)) :
    Commute (τ.units z) (τ.underlyingUnit g) := by
  have h : Commute (τ.units z) (τ.units (τ.underlyingUnit g)) := by
    change τ.units z * τ.units (τ.underlyingUnit g) = τ.units (τ.underlyingUnit g) * τ.units z
    simpa only [units_mul] using congrArg τ.units hz.eq.symm
  have he : τ.underlyingUnit g * τ.units (τ.underlyingUnit g) = scalarUnits (τ.multiplier g) :=
    (τ.mem_similitudes_iff_units _).mp g.property
  rw [eq_mul_inv_of_mul_eq he]
  exact (scalarUnits_commute _ _).symm.mul_right h.inv_right

theorem refl (τ : AlgebraInvolution R B) (g : τ.similitudes) (x : Bˣ) : GramRelated τ g x x :=
  ⟨1, 1, Commute.one_left _, by simp [leftGram]⟩

variable (hc : ∀ a b : Bˣ, Commute a (τ.underlyingUnit g) →
  Commute b (τ.underlyingUnit g) → Commute a b)

include hc in
theorem symm (h : GramRelated τ g x y) : GramRelated τ g y x := by
  obtain ⟨c, z, hz, rfl⟩ := h
  have hi : τ.leftGram z⁻¹ = (τ.leftGram z)⁻¹ := by
    rw [leftGram, units_inv, leftGram, (hc _ _ hz (adjoint_commute hz)).eq, mul_inv_rev]
  refine ⟨c⁻¹, z⁻¹, hz.inv_left, ?_⟩
  rw [hi, _root_.map_inv, mul_assoc (scalarUnits c), inv_mul_cancel_left, mul_inv_cancel_right]

include hc in
theorem trans (h : GramRelated τ g x y) (h' : GramRelated τ g y w) :
    GramRelated τ g x w := by
  obtain ⟨c, z, hz, rfl⟩ := h
  obtain ⟨d, u, hu, rfl⟩ := h'
  have hm : τ.leftGram (z * u) = τ.leftGram z * τ.leftGram u := by
    rw [leftGram_mul, mul_assoc, (hc (τ.leftGram u) _ (hu.mul_left (adjoint_commute hu))
      (adjoint_commute hz)).eq, ← mul_assoc]
    rfl
  refine ⟨d * c, z * u, hz.mul_left hu, ?_⟩
  simp only [hm, _root_.map_mul, mul_assoc]

end GramRelated
end Gram

open private regularRationalUnits_commute regularExtendedUnits_commute from
  Langlands.Shimura.PEL.HarrisKottwitzRegularStableFibre
open private regular_centralizer_mem from
  Langlands.Shimura.PEL.HarrisKottwitzVirtualChangeCommutantProof

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {γ : D.rationalInvolution.similitudes}

local notation "σ" => D.rationalInvolution
local notation "S" => D.similitudeSubfield γ

namespace VirtualChange

/-- A change viewed as a unit of the ambient algebra. -/
def unit (b : VirtualChange (D := D) γ) : Aˣ := Units.map (S).val.toMonoidHom b.val

theorem unit_commute (b : VirtualChange (D := D) γ) : Commute b.unit ((σ).underlyingUnit γ) := by
  apply Units.ext
  exact (Algebra.commute_of_mem_adjoin_self b.val.val.property).symm.eq

theorem unit_fixed (b : VirtualChange (D := D) γ) : (σ).units b.unit = b.unit :=
  Units.ext b.property

/-- A fixed unit in the regular centralizer is a change. -/
def ofUnit (hD : D.IsDivision) (hreg : IsRegularRational D γ) (b : Aˣ)
    (hb : Commute b ((σ).underlyingUnit γ)) (hs : (σ).units b = b) :
    VirtualChange (D := D) γ := by
  have hm (x : Aˣ) (hx : Commute x ((σ).underlyingUnit γ)) : x.val ∈ S := by
    rw [regular_centralizer_mem D γ hD hreg, Subalgebra.mem_centralizer_iff]
    rintro _ rfl'
    rw [Set.mem_singleton_iff.mp rfl']
    exact congrArg Units.val hx.eq.symm
  exact ⟨⟨⟨b.val, hm b hb⟩, ⟨(b⁻¹).val, hm b⁻¹ hb.inv_left⟩,
    Subtype.ext b.val_inv, Subtype.ext b.inv_val⟩, congrArg Units.val hs⟩

@[simp] theorem unit_ofUnit (hD : D.IsDivision) (hreg : IsRegularRational D γ) (b : Aˣ)
    (hb : Commute b ((σ).underlyingUnit γ)) (hs : (σ).units b = b) :
    (ofUnit hD hreg b hb hs).unit = b := rfl

theorem equivalent_iff_gramRelated (F : Type) [Field F] [Algebra ℚ F]
    (b b' : VirtualChange (D := D) γ) :
    b.Equivalent F b' ↔ GramRelated ((σ).baseChange F) ((σ).diagonalPoints F γ)
      (extendUnit (F := ℚ) F b.unit) (extendUnit (F := ℚ) F b'.unit) := by
  let τ := (σ).baseChange F
  let g := (σ).diagonalPoints F γ
  have hcomm (z : (F ⊗[ℚ] A)ˣ) : Commute z (τ.underlyingUnit g) ↔
      Commute z.val (1 ⊗ₜ[ℚ] ((σ).underlyingUnit γ : A)) :=
    ⟨fun h => congrArg Units.val h.eq, fun h => Units.ext h.eq⟩
  constructor
  · rintro ⟨a, z, hz, h⟩
    refine ⟨a, τ.units z, GramRelated.adjoint_commute ((hcomm z).mpr hz), ?_⟩
    change _ = scalarUnits a * (_ * τ.leftGram (τ.units z))
    rw [leftGram, units_units]
    apply Units.ext
    rw [Algebra.smul_def, mul_assoc] at h
    exact h
  · rintro ⟨a, z, hz, h⟩
    refine ⟨a, τ.units z, (hcomm _).mp (GramRelated.adjoint_commute hz), ?_⟩
    rw [Algebra.smul_def, mul_assoc]
    change _ = _ * (_ * ((τ.units (τ.units z)).val * _))
    rw [units_units]
    exact congrArg Units.val h

/-- Over the rational field tensoring can be omitted. -/
theorem equivalent_rat_iff_gramRelated (b b' : VirtualChange (D := D) γ) :
    b.Equivalent ℚ b' ↔ GramRelated (σ) γ b.unit b'.unit := by
  rw [equivalent_iff_gramRelated]
  let e := Algebra.TensorProduct.lid ℚ A
  let j := Units.map e.symm.toMonoidHom
  have hi : Function.Injective j := by
    intro x y h
    exact Units.ext (e.symm.injective (congrArg Units.val h))
  have hs (c : ℚˣ) : j (scalarUnits c) = scalarUnits c := Units.ext (e.symm.commutes c.val)
  have ht (c : ℚˣ) (z : Aˣ) :
      j (scalarUnits c * (b.unit * (σ).leftGram z)) =
        scalarUnits c * (j b.unit * ((σ).baseChange ℚ).leftGram (j z)) := by
    rw [_root_.map_mul, _root_.map_mul, hs]
    exact congrArg (fun u => scalarUnits c * (j b.unit * u)) ((σ).leftGram_extendUnit ℚ z).symm
  constructor
  · rintro ⟨c, z, hz, he⟩
    let x := Units.map e.toMonoidHom z
    have hx : j x = z := Units.ext (e.symm_apply_apply z.val)
    rw [← hx] at hz he
    refine ⟨c, x, hi ?_, hi (he.trans (ht c x).symm)⟩
    · rw [_root_.map_mul, _root_.map_mul]
      exact hz.eq
  · rintro ⟨c, z, hz, he⟩
    exact ⟨c, j z, hz.map j, (congrArg j he).trans (ht c z)⟩

end VirtualChange
end Langlands.Shimura.PEL.KottwitzPointCount
