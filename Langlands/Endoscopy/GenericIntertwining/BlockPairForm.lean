import Langlands.Endoscopy.GenericIntertwining.BlockJacquetSlice
import Langlands.Representation.Tensor.ProductFunctionals

/-! # Contracting a product of Whittaker forms at an adjacent pair -/

noncomputable section

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Endoscopy.GenericIntertwining.BlockLine

open GeneralLinear NormalizedIntertwining HarmonicAnalysis BlockModels Whittaker
open FiniteTensor (productFunctional productFunctional_tprod external_tprod)

universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

variable {N : ℕ} {B : BlockShape N} {π : Blocks.{u,v} F.canonicalTopologicalData B}

/-- A scalar times the product of individual Whittaker forms on pure tensors. -/
def ProductWhittakerForm (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π)) : Prop :=
  ∃ c : ℂ, ∃ ℓ : ∀ i, Module.Dual ℂ (π i : Type v),
    (∀ i : Fin B.length, ℓ i ∈ Whittaker.functionals (upperUnipotent (B.size i) F.Carrier)
      (entrywiseCharacter ψ.complex (B.size i)) (π i).representation) ∧
    ∀ (x : ∀ i, (π i : Type v)), ω (PiTensorProduct.tprod ℂ x) = c * ∏ i, ℓ i (x i)

variable {ψ : UnitaryAdditiveCharacter F.Carrier} {ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π)}

private theorem product_mem (ℓ : ∀ i, Module.Dual ℂ (π i : Type v))
    (hℓ : ∀ i : Fin B.length, ℓ i ∈ Whittaker.functionals (upperUnipotent (B.size i) F.Carrier)
      (entrywiseCharacter ψ.complex (B.size i)) (π i).representation) :
    productFunctional (V := fun i => (π i : Type v)) ℓ ∈
      Whittaker.functionals (leviUpperUnipotent (F := F.Carrier) B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor F.canonicalTopologicalData B π 0).representation := by
  intro n x
  let b : B.Levi F.Carrier := n.val
  induction x using PiTensorProduct.induction_on with
  | add a d ha hd => erw [map_add, map_add, ha, hd, map_add, mul_add]
  | smul_tprod r x =>
    have ht (i : Fin B.length) : (twistedBlocks F.canonicalTopologicalData B π 0 i).representation (b i) (x i) =
        (π i).representation (b i) (x i) := by
      change (F.canonicalTopologicalData.determinantComplexPower (B.size i) 0 (b i) : ℂ) •
        (π i).representation (b i) (x i) = _
      simp [F.canonicalTopologicalData.determinantComplexPower_zero]
    have h : (leviTensor F.canonicalTopologicalData B π 0).representation n.val (PiTensorProduct.tprod ℂ x) =
        PiTensorProduct.tprod ℂ (fun i => (π i).representation (b i) (x i)) :=
      (external_tprod (fun i => (twistedBlocks F.canonicalTopologicalData B π 0 i).representation) b x).trans
        (congrArg (PiTensorProduct.tprod ℂ) (funext ht))
    erw [map_smul, h, map_smul, map_smul, productFunctional_tprod, productFunctional_tprod,
      leviWhittakerCharacter_apply, Units.coe_prod, smul_eq_mul, smul_eq_mul, mul_left_comm,
      ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => hℓ i (leviUpperUnipotentCoordinate B i n) (x i)

private abbrev shapeBlocks {R : BlockShape N} (h : B = R) (π : Blocks.{u,v} F.canonicalTopologicalData B) :
    Blocks.{u,v} F.canonicalTopologicalData R := h ▸ π

private def shapeEntries {R : BlockShape N} (h : B = R) (π : Blocks.{u,v} F.canonicalTopologicalData B)
    (x : ∀ i, π i) : ∀ i, shapeBlocks h π i := by
  cases h
  exact x

private theorem product_shape {R : BlockShape N} (h : B = R) (π : Blocks.{u,v} F.canonicalTopologicalData B)
    (ℓ : ∀ i, Module.Dual ℂ (π i : Type v))
    (hℓ : ∀ i : Fin B.length, ℓ i ∈ Whittaker.functionals (upperUnipotent (B.size i) F.Carrier)
      (entrywiseCharacter ψ.complex (B.size i)) (π i).representation) :
    ∃ η : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData R (shapeBlocks h π)),
      η ∈ Whittaker.functionals (leviUpperUnipotent R) (leviWhittakerCharacter R ψ.complex)
        (leviTensor F.canonicalTopologicalData R (shapeBlocks h π) 0).representation ∧
      ∀ (x : ∀ i, (π i : Type v)), η (PiTensorProduct.tprod ℂ (shapeEntries h π x)) = ∏ i, ℓ i (x i) := by
  cases h
  exact ⟨productFunctional ℓ, product_mem (π := π) ℓ hℓ, productFunctional_tprod ℓ⟩

private theorem split_product {ι : Type} [Fintype ι] [DecidableEq ι] (m : ι) (f : ι → ℂ) :
    (∏ i, f i) = (∏ a : ({m}ᶜ : Set ι), f a) * f m := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i = m) f, mul_comm]
  congr 1
  simp
  exact congrArg f (Subtype.property (default : {i // i = m}))

variable {i j : Fin B.length} (hij : i.val + 1 = j.val)
local notation "bound" => (Eq.mp (congrArg (· < B.length) hij.symm) j.isLt)
local notation "D" => B.adjacentMerge i.val bound
local notation "m" => B.adjacentMergeIndex i.val bound
local notation "S" => B.adjacentRefinement i.val bound
local notation "L" => B.adjacentBlockEquiv i.val bound
local notation "Q" => Shahidi.twoBlocks (B.size i) (B.size j) (B.positive i) (B.positive j)
local notation "ρ" => adjacentPairBlocks B hij π

/-- Keep the product on the two merged slots as the pair form. Absorb the
scalar into a single outside form, valid at every unramified parameter. -/
theorem ProductWhittakerForm.pair (hω : ProductWhittakerForm (π := π) ψ ω) (hn : ω ≠ 0) :
    ∃ η : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData (Q) (ρ)), η ≠ 0 ∧
      η ∈ Whittaker.functionals (leviUpperUnipotent (F := F.Carrier) (Q))
        (leviWhittakerCharacter (Q) ψ.complex)
        (leviTensor F.canonicalTopologicalData (Q) (ρ) 0).representation ∧
      ∀ s, ∃ α : AdjacentOutsideDual B hij π s,
        ∀ x, ω x = η (adjacentPairSliceValue B hij π s α x) := by
  obtain ⟨c, ℓ, hℓ, hprod⟩ := hω
  let slot (a : Fin (D).length) (b : Fin (S a).length) := ℓ (L ⟨a, b⟩)
  let α : AdjacentCompactOutsideDual B hij π :=
    c • productFunctional (fun a : ({m}ᶜ : Set (Fin (D).length)) => productFunctional (slot a))
  obtain ⟨η, hη, he⟩ := product_shape (ψ := ψ) (adjacentRefinement_merged_eq_rankCast B hij).symm
    (adjacentComponentBlocks B hij π m) (slot m) (fun b => hℓ (L ⟨m,b⟩))
  have hf (s : Fin B.length → ℂ) (x : BlockTensor F.canonicalTopologicalData B π) :
      ω x = η (adjacentPairSliceValue B hij π s (adjacentOutsideDualAt B hij π s α) x) := by
    induction x using PiTensorProduct.induction_on with
    | add a b ha hb => erw [map_add, map_add, map_add, ha, hb]
    | smul_tprod r v =>
      erw [map_smul, map_smul, map_smul, hprod, adjacentPairSliceValue_tprod,
        adjacentMergedValueEquiv_symm_tprod_apply, map_smul]
      have hpair : η (PiTensorProduct.tprod ℂ (adjacentPairTensorEntry B hij π v)) =
          ∏ b : Fin (S m).length, slot m b (v (L ⟨m,b⟩)) :=
        he (fun b => v (L ⟨m,b⟩))
      erw [hpair, ← Equiv.prod_comp (L) (fun k => ℓ k (v k)), Fintype.prod_sigma,
        split_product (m)]
      simp only [α, LinearMap.smul_apply, productFunctional_tprod, smul_eq_mul, mul_assoc]
      rfl
  refine ⟨η, ?_, hη, fun s => ⟨adjacentOutsideDualAt B hij π s α, hf s⟩⟩
  intro hzero
  apply hn
  apply LinearMap.ext
  intro x
  rw [hf 0, hzero]
  rfl

end Langlands.Endoscopy.GenericIntertwining.BlockLine
