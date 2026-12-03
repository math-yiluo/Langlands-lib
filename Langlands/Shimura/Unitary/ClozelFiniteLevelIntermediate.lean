import Langlands.Shimura.Unitary.ClozelRealSimilitudeFactorization
import Langlands.Shimura.Unitary.ClozelIntermediateAdelicClosed
import Langlands.Global.AdelicGroupProduct

/-! # The finite-level neighborhood of the intermediate adelic subgroup -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Set Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))

set_option quotPrecheck false

local notation "R" => CommRingCat.of ℚ
local notation "G" => D.rationalGroupScheme
local notation "U" => D.rationalUnitaryGroupScheme
local notation "S₀" => (Gm (Spec R)).toGrp
local notation "J" => D.clozelIntermediateAdelicSubgroup
local notation "ν" => AdelicGroupPoints.map ℚ G S₀ D.rationalMultiplier
local notation "unitary" => AdelicGroupPoints.map ℚ U G D.rationalUnitaryInclusion
local notation "Gₐ" => AdelicGroupPoints ℚ G
local notation "Gf" => FiniteAdelicGroupPoints ℚ G
local notation "Bₐ" => CommAlgCat.of ℚ (Adeles ℚ)
local notation "prf" => AdelicGroupPoints.finite ℚ G

/-- The intermediate subgroup is normal because it contains the multiplier kernel. -/
theorem clozelIntermediateAdelicSubgroup_normal : (J).Normal := by
  constructor
  intro x hx g
  let a := x⁻¹ * (g * x * g⁻¹)
  let e := GroupScheme.kernelPointsEquiv D.rationalMultiplier ((algSpec R).obj (op Bₐ))
  have ha : ν a = 1 := by
    change ν (x⁻¹ * (g * x * g⁻¹)) = 1
    apply (Gm.affineUnitsEquiv R Bₐ).injective
    simp [map_mul, map_inv, mul_comm, mul_left_comm, mul_assoc]
  obtain ⟨u, hu⟩ : ∃ u : AdelicGroupPoints ℚ U, unitary u = a :=
    ⟨e.symm ⟨a, ha⟩, congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)⟩
  have hU : unitary u ∈ J := (show (unitary).toMonoidHom.range ≤ J from le_sup_right) ⟨u, rfl⟩
  have hm := (J).mul_mem hx hU
  rwa [hu, show x * a = g * x * g⁻¹ by exact mul_inv_cancel_left x _] at hm

variable {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ) [Module.Finite ℚ A]
  (hpos : 3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished)
  (L : Subgroup (FiniteAdelicGroupPoints ℚ D.rationalGroupScheme))

local notation "K" => L.map (ofFinite ℚ G).toMonoidHom

/-- At an open finite level the product of the intermediate subgroup and that level
is open in the full adelic group. -/
def clozelFiniteLevelOpenSubgroup
    (hL : IsOpen (L : Set (FiniteAdelicGroupPoints ℚ D.rationalGroupScheme))) :
    OpenSubgroup (AdelicGroupPoints ℚ D.rationalGroupScheme) where
  toSubgroup := J ⊔ K
  isOpen' := by
    let M := (J ⊔ K : Subgroup Gₐ)
    apply M.isOpen_of_mem_nhds (g := 1)
    have hV : ((prf) ⁻¹' (L : Set Gf)) ∈ 𝓝 (1 : Gₐ) :=
      (hL.preimage (prf).continuous).mem_nhds (by simpa using L.one_mem)
    refine Filter.mem_of_superset hV fun x hx => ?_
    have hinf : ofInfinite ℚ G (infinite ℚ G x) ∈ J :=
      D.ofInfinite_mem_clozelIntermediateAdelicSubgroup C hpos _
    have hf : ofFinite ℚ G (prf x) ∈ K := ⟨prf x, hx, rfl⟩
    have he : ofInfinite ℚ G (infinite ℚ G x) * ofFinite ℚ G (prf x) = x := by
      rw [ofInfinite_eq_pair, ofFinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one, one_mul,
        pair_projections]
    exact he ▸ Subgroup.mul_mem_sup hinf hf

variable (hL : IsOpen (L : Set (FiniteAdelicGroupPoints ℚ D.rationalGroupScheme)))

local notation "O" => D.clozelFiniteLevelOpenSubgroup C hpos L hL

theorem mem_clozelFiniteLevelOpenSubgroup (x : Gₐ) :
    x ∈ O ↔ ∃ j ∈ J, ∃ k ∈ L, j * ofFinite ℚ G k = x := by
  letI : (J).Normal := D.clozelIntermediateAdelicSubgroup_normal
  change x ∈ (J ⊔ K : Subgroup Gₐ) ↔ _
  rw [Subgroup.mem_sup_of_normal_left]
  constructor
  · rintro ⟨j, hj, _, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨j, hj, k, hk, rfl⟩
  · rintro ⟨j, hj, k, hk, rfl⟩
    exact ⟨j, hj, ofFinite ℚ G k, ⟨k, hk, rfl⟩, rfl⟩

end Langlands.Shimura.CentralSimpleUnitaryData
