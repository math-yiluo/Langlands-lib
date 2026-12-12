import Langlands.Covering.KazhdanPatterson.KPCoveredLeviScalarNorms
import Langlands.Covering.KazhdanPatterson.KPCentralUnitarization
import Langlands.Covering.KazhdanPatterson.KPTemperedSquareIntegrableSummandStatement

/-! # Detecting unitary block characters on the covered Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson.TemperedSummand

open GeneralLinear (BlockShape scalar determinant)
open NormalizedTwoCocycle.Extension (projection sectionMap projection_sectionMap)
open Multiplicative (toAdd)
open scoped NNReal

attribute [local instance] trivialCoefficientAction

/-- The given element acts by a scalar of absolute value one. -/
def ActsByUnit {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (x : G) : Prop :=
  ∃ t : ℂ, ‖t‖ = 1 ∧ ∀ v, ρ x v = t • v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n]
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

set_option quotPrecheck false
local notation "ϖ" => (LocalFieldData.ofInstances F).uniformizerUnit

include hn in
private theorem unitary_of_uniformizer (hr : 0 < r)
    (z₀ : Subgroup.center σ.Extension) (hz : projection σ z₀.val = scalar (ϖ) ^ n)
    (χ : Subgroup.center σ.Extension →* ℂˣ) (hu : ‖(χ z₀ : ℂ)‖ = 1) :
    letI := D.topology
    IsOpen (χ.ker : Set (Subgroup.center σ.Extension)) →
      ∀ z, ‖(χ z : ℂ)‖ = 1 := by
  let := D.topology
  let := D.isTopologicalGroup
  intro hχ z
  let δ := kpCentralDeterminantOrder σ
  have hz₀ : (δ z₀).toAdd = (r * n : ℕ) := by
    change (LocalFieldData.ofInstances F).ord (determinant (projection σ z₀.val) : F) = _
    rw [hz, ← map_pow, ← zpow_natCast, ord_determinant_scalar_uniformizer_zpow, Nat.cast_mul]
  let f := PositiveCharacter.normCharacter χ
  have hunit (x : Subgroup.center σ.Extension) : f x = 1 ↔ ‖(χ x : ℂ)‖ = 1 := by
    rw [← Units.val_inj, ← NNReal.coe_inj]
    rfl
  have hf₀ : f z₀ = 1 := (hunit z₀).mpr hu
  let k := (δ z).toAdd
  have hzδ : z ^ (r * n) * (z₀ ^ k)⁻¹ ∈ δ.ker := by
    apply Multiplicative.toAdd.injective
    change (δ (z ^ (r * n) * (z₀ ^ k)⁻¹)).toAdd = 0
    rw [map_mul, map_inv, map_pow, map_zpow, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_zpow,
      hz₀, nsmul_eq_mul, zsmul_eq_mul]
    change (↑(r * n) : ℤ) * k + -(k * ↑(r * n)) = 0
    ring
  have hf := PositiveCharacter.eq_one_on_compact f
    (PositiveCharacter.isOpen_ker_normCharacter χ hχ) δ.ker
    (isCompact_kpCentralDeterminantOrder_ker σ D hr hn) ⟨_, hzδ⟩
  change f (z ^ (r * n) * (z₀ ^ k)⁻¹) = 1 at hf
  rw [map_mul, map_inv, map_pow, map_zpow, hf₀, one_zpow, inv_one, mul_one] at hf
  exact (hunit z).mp (nnrealUnits_eq_one_of_pow_eq_one (Nat.mul_ne_zero hr.ne' (NeZero.ne n)) hf)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem norm_eq_of_projection_eq (χ : Subgroup.center σ.Extension →* ℂˣ)
    (x y : Subgroup.center σ.Extension) (h : projection σ x.val = projection σ y.val) :
    ‖(χ x : ℂ)‖ = ‖(χ y : ℂ)‖ := by
  have hk : (x * y⁻¹).val ∈ (projection σ).ker := by
    change projection σ (x.val * y.val⁻¹) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have he : (x * y⁻¹) ^ n = 1 := Subtype.ext (σ.ker_projection_pow n (fun a => Subtype.ext a.property) _ hk)
  have hu : ‖(χ (x * y⁻¹) : ℂ)‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne n)).mp
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow, he, map_one, Units.val_one, norm_one]
  calc
    _ = ‖(χ (x * y⁻¹ * y) : ℂ)‖ := by rw [inv_mul_cancel_right]
    _ = _ := by rw [map_mul, Units.val_mul, norm_mul, hu, one_mul]

variable (B : BlockShape r)

/-- Each individual block admits a central lift of the uniformizer power acting unitarily. -/
def UnitBlocks {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (leviPreimage B σ) V) : Prop :=
  ∀ i : Fin B.length, ∃ z : Subgroup.center (leviPreimage B σ),
    (∀ j, coveredLeviBlockProjection B σ z.val j = scalar (if j = i then ϖ else 1) ^ n) ∧
      ActsByUnit ρ z.val

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F)) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)
  (π : ∀ i : Fin B.length, KPGenuineSmoothRep.{0, 0} (twistedBlockCocycle B κ H c i) (Dᵢ i).topology ε)
  (ω : Subgroup.center σ.Extension →* ℂˣ)
  (τ : KPGenuineLeviSmoothRep.{0, 0} σ D.topology ε B)

local notation "G" => twistedBlockCocycle B κ H c

set_option maxHeartbeats 1200000 in
/-- The uniformizer tests on the Levi give unitary central characters on all tensor factors. -/
theorem unitary_of_unitBlocks
    (hτ : IsGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hA Dᵢ hB π ω τ)
    (hi : ∀ i, letI := (Dᵢ i).topology; (π i).obj.IsIrreducible)
    (hu : letI := D.topology; UnitBlocks σ B τ.obj.representation) :
    ∀ i, letI := (Dᵢ i).topology; Nonempty (UnitaryCentralCharacter (π i).obj.representation) := by
  let := D.topology
  let : ∀ i, TopologicalSpace ((G) i).Extension := fun i => (Dᵢ i).topology
  let : ∀ i, IsTopologicalGroup ((G) i).Extension := fun i => (Dᵢ i).isTopologicalGroup
  choose χ hχ using fun j =>
    exists_centralCharacter_of_irreducible_localCover ((G) j) (Dᵢ j) (π j).obj (hi j)
  intro i
  obtain ⟨z, hz, t, ht, htact⟩ := hu i
  let a : Fin B.length → Fˣ := fun j => if j = i then ϖ else 1
  let y (j : Fin B.length) : Subgroup.center ((G) j).Extension :=
    ⟨sectionMap ((G) j) (scalar (a j) ^ n),
      mem_center_of_projection_eq_scalar_power ((G) j) n hA (projection_sectionMap _ _)⟩
  let b (j : Fin B.length) := ‖(χ j (y j) : ℂ)‖
  have hb (j : Fin B.length) (x : ((G) j).Extension)
      (hx : projection ((G) j) x = scalar (a j) ^ n) :
      ∃ s : ℂ, ‖s‖ = b j ∧ ∀ v, (π j).obj.representation x v = s • v := by
    let X : Subgroup.center ((G) j).Extension :=
      ⟨x, mem_center_of_projection_eq_scalar_power ((G) j) n hA hx⟩
    exact ⟨_, norm_eq_of_projection_eq ((G) j) (χ j) X (y j) hx, hχ j X⟩
  obtain ⟨s, hs, hsact⟩ := hτ.scalar_norm_of_blockScalarPower B n σ hn D ε κ H c m hA Dᵢ hB π ω τ z a hz b hb
  have hy : projection ((G) i) (y i).val = scalar (ϖ) ^ n := by
    change scalar (a i) ^ n = _
    simp [a]
  have hb₁ : b i = 1 := by
    let : Representation.IsIrreducible τ.obj.representation := hτ.1
    let : Nontrivial τ.obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (leviPreimage B σ))
      τ.obj.representation.asModule
    obtain ⟨v, hv⟩ := exists_ne (0 : τ.obj)
    have he := smul_left_injective ℂ hv ((hsact v).symm.trans (htact v))
    rw [Finset.prod_eq_single i, he, ht] at hs
    · exact hs.symm
    · intro j _ hji
      have hp : projection ((G) j) (y j).val = projection ((G) j) 1 := by
        change scalar (a j) ^ n = _
        simp [a, hji]
      exact (norm_eq_of_projection_eq ((G) j) (χ j) (y j) 1 hp).trans (by simp)
    · simp
  let : Representation.IsIrreducible (π i).obj.representation := hi i
  let : Nontrivial (π i).obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ ((G) i).Extension)
    (π i).obj.representation.asModule
  have hopen := SmoothRep.HasCentralCharacter.isOpen_ker (π i).obj (ω := χ i) (hχ i)
  exact ⟨⟨χ i, hopen, unitary_of_uniformizer ((G) i) (Dᵢ i) hn (B.positive i) (y i) hy (χ i) hb₁ hopen,
    hχ i⟩⟩

end Langlands.KazhdanPatterson.TemperedSummand
