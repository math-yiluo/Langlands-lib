import Langlands.Covering.BrylinskiDeligne.LocalTorusCoverTame
import Langlands.Covering.BrylinskiDeligne.TypeARankOneMatsumotoKernelProof
import Langlands.Covering.KazhdanPatterson.HilbertPushoutCovers
import Langlands.Covering.KazhdanPatterson.KPUnramifiedPrincipalSeriesStatement
import Langlands.KTheory.HilbertNormResidueLocalLawsProof
import Langlands.Representation.Plancherel.LocalFieldUnits

/-! # The arithmetic Kazhdan–Patterson cover at general linear rank one -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne
open GeneralLinear (BlockShape determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open ValuativeRel KTheory Filter Topology
open Langlands.Covering.BrylinskiDeligne.LocalTorusCover
  (orderHom mem_ker_orderHom hilbertNormResidue_eq_one_of_mem_ker)
open Langlands.ClassFieldTheory.Local (normalizedUnitOrder_eq_zero_iff)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)

include hζ in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem degree_nonzero : (n : F) ≠ 0 :=
  (((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec).neZero').out

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n] in
private def rankOneKernel : SymplecticSteinbergK2 F ≃* (typeASteinbergProjection 1 F).ker :=
  (typeARankOneMatsumotoKernel F).2.choose

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n] in
private theorem rankOneKernel_symbol (a b : Fˣ) :
    rankOneKernel (SymplecticSteinbergK2.symbol a b) = typeASteinbergDefect (TypeARoot.simple (0 : Fin 1)) a b := by
  apply Subtype.ext
  exact (typeARankOneMatsumotoKernel F).2.choose_spec (TypeARoot.simple (0 : Fin 1)) ⟨0, rfl⟩ a b

/-- The arithmetic rank-one Kazhdan–Patterson cocycle from the actual
    symplectic kernel of `SL₂` and the arithmetic Hilbert symbol. -/
def kpRankOneArithmeticCocycle (c : ℤ) : CentralTwoCocycle (GeneralLinear 1 F) (rootsOfUnity n F) :=
  symplecticKPCocycle hζ (hilbertNormResiduePairing hζ)
    (fun a b hab => hilbertNormResidue_steinberg hζ a b hab)
    (typeARankOneMatsumotoKernel F).1 rankOneKernel c

/-- On rank one the cocycle is the determinant pairing to the power `c`. -/
theorem kpRankOneArithmeticCocycle_apply (c : ℤ) (g h : GeneralLinear 1 F) :
    kpRankOneArithmeticCocycle hζ c (g, h) = hilbertNormResidue hζ (determinant g) (determinant h) ^ c :=
  symplecticKPCocycle_apply hζ (hilbertNormResiduePairing hζ)
    (fun a b hab => hilbertNormResidue_steinberg hζ a b hab)
    (typeARankOneMatsumotoKernel F).1 rankOneKernel (TypeARoot.simple (0 : Fin 1)) rankOneKernel_symbol
    (hilbertNormResidue_mul_swap hζ) c g h

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem diag_const_det (g : GeneralLinear 1 F) :
    diagonalUnits (fun _ : Fin 1 => determinant g) = g := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i
  fin_cases j
  simp [GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.GeneralLinearGroup.val_det_apply]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem determinant_injective : Function.Injective (determinant (n := 1) (R := F)) := by
  intro g h e
  rw [← diag_const_det g, ← diag_const_det h, e]

variable (c : ℤ)

local notation "σ" => kpRankOneArithmeticCocycle hζ c

private theorem arithmetic_cocycle_trivial_of_power (g h : GeneralLinear 1 F)
    (hg : determinant g ∈ (powMonoidHom n : Fˣ →* Fˣ).range) : σ (g, h) = 1 ∧ σ (h, g) = 1 := by
  obtain ⟨b, hb⟩ := hg
  change b ^ n = determinant g at hb
  rw [kpRankOneArithmeticCocycle_apply, kpRankOneArithmeticCocycle_apply, ← hb]
  change ((hilbertNormResiduePairing hζ) (b ^ n) (determinant h)) ^ c = 1 ∧
    ((hilbertNormResiduePairing hζ) (determinant h) (b ^ n)) ^ c = 1
  have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
  rw [map_pow, MonoidHom.pow_apply, map_pow, hA, hA, one_zpow]
  exact ⟨rfl, rfl⟩

private theorem section_mem_center_of_power (g : GeneralLinear 1 F)
    (hg : determinant g ∈ (powMonoidHom n : Fˣ →* Fˣ).range) :
    sectionMap σ g ∈ Subgroup.center (σ).Extension := by
  apply Subgroup.mem_center_iff.mpr
  intro x
  have h := arithmetic_cocycle_trivial_of_power hζ c g x.right hg
  apply NormalizedTwoCocycle.Extension.ext
  · simp only [NormalizedTwoCocycle.Extension.mul_left, NormalizedTwoCocycle.Extension.sectionMap_left,
      NormalizedTwoCocycle.Extension.sectionMap_right, smul_one, h.1, h.2, mul_one, one_mul]
    rfl
  · apply determinant_injective
    change determinant (x.right * g) = determinant (g * x.right)
    rw [map_mul, map_mul, mul_comm]

private def integralBase : OpenSubgroup (GeneralLinear 1 F) :=
  GeneralLinearGroup.integralOpenSubgroup (Fin 1) (FML.ringOfIntegers F) Valuation.isOpen_integer

private def splitOn (B : OpenSubgroup (GeneralLinear 1 F)) (hB : ∀ g h : B, σ (g.val, h.val) = 1) :
    LocalSplitData (projection σ) where
  base := B
  lift := {
    toFun g := sectionMap σ g.val
    map_one' := rfl
    map_mul' g h := by
      change sectionMap σ (g.val * h.val) = sectionMap σ g.val * sectionMap σ h.val
      rw [NormalizedTwoCocycle.Extension.sectionMap_mul, hB, map_one, one_mul] }
  projects g := projection_sectionMap σ g.val
  conjugate_range x := by
    let U := determinantPowerOpenSubgroup n (degree_nonzero hζ) 1
    have ho : IsOpen {g : B | g.val ∈ U} := U.isOpen.preimage continuous_subtype_val
    refine ⟨{g : B | g.val ∈ U}, ho.mem_nhds (show (1 : GeneralLinear 1 F) ∈ U from U.one_mem), ?_⟩
    intro g hg
    have h := Subgroup.mem_center_iff.mp (section_mem_center_of_power hζ c g.val hg) x
    change x * sectionMap σ g.val * x⁻¹ ∈ _
    rw [h, mul_inv_cancel_right]
    exact ⟨g, rfl⟩

/-- In rank one, the integral matrices with determinant an `n`-th power
    form an open subgroup on which the arithmetic cover splits. -/
def kpRankOneOpenSplit : LocalSplitData (projection σ) :=
  splitOn hζ c ((integralBase (F := F)) ⊓ determinantPowerOpenSubgroup n (degree_nonzero hζ) 1)
    (fun g h => (arithmetic_cocycle_trivial_of_power hζ c g.val h.val g.property.2).1)

private theorem mem_orderKer_of_integral_det (g : integralBase (F := F)) :
    determinant g.val ∈ (orderHom F).ker := by
  have hx := determinant_mem_unitSubgroup (FML.ringOfIntegers F) g.property
  let a := determinant g.val
  let v := valuation F
  have ha : v (a : F) ≤ 1 := hx.1
  have hai : v ((a⁻¹ : Fˣ) : F) ≤ 1 := hx.2
  rw [Units.val_inv_eq_inv_val, map_inv₀] at hai
  have hp : 0 < v (a : F) := pos_iff_ne_zero.mpr ((map_ne_zero v).mpr a.ne_zero)
  rw [mem_ker_orderHom, normalizedUnitOrder_eq_zero_iff]
  exact le_antisymm ha ((inv_le_one₀ hp).mp hai)

/-- At tame degree the arithmetic rank-one cover splits on the full integral
    group by the normalized cocycle section. -/
def kpRankOneIntegralSplit (htame : (n : 𝓀[F]) ≠ 0) : LocalSplitData (projection σ) :=
  splitOn hζ c integralBase fun g h => by
    rw [kpRankOneArithmeticCocycle_apply, hilbertNormResidue_eq_one_of_mem_ker hζ htame
      (mem_orderKer_of_integral_det g) (mem_orderKer_of_integral_det h), one_zpow]

/-- The tame rank-one section has the three normalizations of the integral
    splitting. Every matrix is diagonal and the upper unipotent is trivial. -/
theorem kpRankOneIntegralSplit_normalized (htame : (n : 𝓀[F]) ≠ 0) :
    IsKPNormalizedIntegralSplitData σ (kpRankOneIntegralSplit hζ c htame) (degree_nonzero hζ) := by
  refine ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro k hk
  have he : k.val = 1 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i
    fin_cases j
    simpa using ((GeneralLinear.mem_upperUnipotent_iff (n := 1) (R := F) k.val).mp hk).2 (0 : Fin 1)
  have he' : k = 1 := Subtype.ext he
  rw [he', map_one]
  exact Subgroup.one_mem _

private theorem splitData_eq_of_lift {D D' : LocalSplitData (projection σ)}
    (hB : D.base = D'.base)
    (hL : ∀ k : D.base, D.lift k = D'.lift ⟨k.val, hB ▸ k.property⟩) : D = D' := by
  cases D
  cases D'
  cases hB
  cases MonoidHom.ext hL
  rfl

/-- In rank one the diagonal normalization determines the integral lift. -/
theorem kpRankOneIntegralSplit_unique (htame : (n : 𝓀[F]) ≠ 0)
    (D : LocalSplitData (projection σ))
    (hD : IsKPNormalizedIntegralSplitData σ D (degree_nonzero hζ)) :
    D = kpRankOneIntegralSplit hζ c htame := by
  let D' := kpRankOneIntegralSplit hζ c htame
  have hB : D.base = D'.base := by
    ext k
    change k ∈ D.base.toSubgroup ↔ k ∈ GeneralLinearGroup.integralSubgroup (Fin 1) (FML.ringOfIntegers F)
    rw [hD.1]
  apply splitData_eq_of_lift hζ c hB
  intro k
  exact hD.2.1 k ⟨fun _ => determinant k.val, (diag_const_det k.val).symm⟩

include hζ in
private theorem tame_of_abs_eq_one (h : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1) :
    (n : 𝓀[F]) ≠ 0 := by
  let a := Units.mk0 (n : F) (degree_nonzero hζ)
  have ha : Langlands.Plancherel.fieldNormUnits F a = 1 := by
    apply Units.ext
    apply NNReal.eq
    exact (Langlands.Plancherel.fieldNormUnits_val F a).trans h
  have hU : a ∈ FML.unitGroup F := by
    rw [← Langlands.Plancherel.fieldNormUnits_ker F, MonoidHom.mem_ker]
    exact ha
  have hv : valuation F ((n : 𝒪[F]) : F) = 1 :=
    (Valuation.mem_unitGroup_iff F (valuation F) a).mp hU
  have hu : IsUnit (n : 𝒪[F]) := (Valuation.integer.integers (valuation F)).isUnit_of_one' hv
  have hr := hu.map (IsLocalRing.residue 𝒪[F])
  rw [map_natCast] at hr
  exact hr.ne_zero

/-- The source's tame absolute value condition gives a unique normalized
    full integral splitting of the arithmetic rank-one cover. -/
theorem existsUnique_kpRankOneIntegralSplit
    (h : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1) :
    ∃! D : LocalSplitData (projection σ), IsKPNormalizedIntegralSplitData σ D (degree_nonzero hζ) :=
  let htame := tame_of_abs_eq_one hζ h
  ⟨kpRankOneIntegralSplit hζ c htame, kpRankOneIntegralSplit_normalized hζ c htame,
    kpRankOneIntegralSplit_unique hζ c htame⟩

end Langlands.KazhdanPatterson
