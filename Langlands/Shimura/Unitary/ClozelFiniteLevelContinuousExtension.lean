import Langlands.Shimura.Unitary.ClozelFiniteLevelIntermediate
import Langlands.Shimura.Unitary.ClozelIntermediateAdelicForms
import Langlands.Representation.Induction.CompactFactorFunctionExtension
import Langlands.Global.AdelicGroupPolish

/-! # Continuous extension at finite level for Clozel's intermediate group -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Set Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.CompactFactorization

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} [Module.Finite ℚ A]

set_option quotPrecheck false

local notation "R" => CommRingCat.of ℚ
local notation "G" => D.rationalGroupScheme
local notation "S₀" => (Gm (Spec R)).toGrp
local notation "Γ" => AdelicGroupPoints.rationalSubgroup ℚ G
local notation "J" => D.clozelIntermediateAdelicSubgroup
local notation "Sₐ" => AdelicGroupPoints ℚ S₀
local notation "Gₐ" => AdelicGroupPoints ℚ G
local notation "Gf" => FiniteAdelicGroupPoints ℚ G
local notation "S" => AlgebraInvolution.SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution
local notation "scalar" => AdelicGroupPoints.map ℚ S₀ G S

private theorem level_image_compact (L : Subgroup Gf) (hLc : IsCompact (L : Set Gf)) :
    IsCompact (L.map (ofFinite ℚ G).toMonoidHom : Set Gₐ) := by
  change IsCompact ((ofFinite ℚ G) '' (L : Set Gf))
  exact hLc.image (ofFinite ℚ G).continuous

private theorem finiteLevel_factor (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)
    (hpos : 3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished) (L : Subgroup Gf) (hL : IsOpen (L : Set Gf))
    (x : Gₐ) (hx : x ∈ D.clozelFiniteLevelOpenSubgroup C hpos L hL) :
    ∃ j ∈ J, ∃ k ∈ L.map (ofFinite ℚ G).toMonoidHom, x = j * k := by
  obtain ⟨j, hj, k, hk, he⟩ := (D.mem_clozelFiniteLevelOpenSubgroup C hpos L hL x).mp hx
  exact ⟨j, hj, ofFinite ℚ G k, ⟨k, hk, rfl⟩, he.symm⟩

/-- Extend a continuous function from the intermediate group at an actual compact open
finite level, with zero values off the open product subgroup. -/
def clozelContinuousExtensionAtFiniteLevel
    (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)
    (hpos : 3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished)
    (L : Subgroup Gf) (hL : IsOpen (L : Set Gf)) (hLc : IsCompact (L : Set Gf))
    (f : C(J, ℂ)) (hf : ∀ (j t : J), (t : Gₐ) ∈ L.map (ofFinite ℚ G).toMonoidHom →
      f (j * t) = f j) : C(Gₐ, ℂ) :=
  extendAcrossOpenCompactProduct (M := J) (N := L.map (ofFinite ℚ G).toMonoidHom)
    D.isClosed_clozelIntermediateAdelicSubgroup (D.level_image_compact L hLc)
    (D.clozelFiniteLevelOpenSubgroup C hpos L hL) le_sup_left le_sup_right
    (D.finiteLevel_factor C hpos L hL) f hf

variable (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)
  (hpos : 3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished)
  (L : Subgroup (FiniteAdelicGroupPoints ℚ D.rationalGroupScheme))
  (hL : IsOpen (L : Set (FiniteAdelicGroupPoints ℚ D.rationalGroupScheme)))
  (hLc : IsCompact (L : Set (FiniteAdelicGroupPoints ℚ D.rationalGroupScheme)))

local notation "K" => L.map (ofFinite ℚ G).toMonoidHom
local notation "O" => D.clozelFiniteLevelOpenSubgroup C hpos L hL

@[simp] theorem clozelContinuousExtensionAtFiniteLevel_mul
    (f : C(J, ℂ)) (hf : ∀ (j t : J), (t : Gₐ) ∈ K → f (j * t) = f j)
    (j : J) (k : L) :
    D.clozelContinuousExtensionAtFiniteLevel C hpos L hL hLc f hf
      ((j : Gₐ) * ofFinite ℚ G k) = f j :=
  extendAcrossOpenCompactProduct_mul (M := J) (N := K)
    D.isClosed_clozelIntermediateAdelicSubgroup (D.level_image_compact L hLc) O
    le_sup_left le_sup_right (D.finiteLevel_factor C hpos L hL) f hf j
    ⟨ofFinite ℚ G k, k.val, k.property, rfl⟩

@[simp] theorem clozelContinuousExtensionAtFiniteLevel_notMem
    (f : C(J, ℂ)) (hf : ∀ (j t : J), (t : Gₐ) ∈ K → f (j * t) = f j)
    {x : Gₐ} (hx : x ∉ O) :
    D.clozelContinuousExtensionAtFiniteLevel C hpos L hL hLc f hf x = 0 :=
  extendAcrossOpenCompactProduct_apply_notMem (M := J) (N := K)
    D.isClosed_clozelIntermediateAdelicSubgroup (D.level_image_compact L hLc) O
    le_sup_left le_sup_right (D.finiteLevel_factor C hpos L hL) f hf hx

theorem clozelContinuousExtensionAtFiniteLevel_restrict
    (f : C(J, ℂ)) (hf : ∀ (j t : J), (t : Gₐ) ∈ K → f (j * t) = f j) (j : J) :
    D.clozelContinuousExtensionAtFiniteLevel C hpos L hL hLc f hf j = f j := by
  simpa only [OneMemClass.coe_one, map_one, mul_one] using
    D.clozelContinuousExtensionAtFiniteLevel_mul C hpos L hL hLc f hf j (1 : L)

theorem clozelContinuousExtensionAtFiniteLevel_right
    (f : C(J, ℂ)) (hf : ∀ (j t : J), (t : Gₐ) ∈ K → f (j * t) = f j) (y : Gₐ) (k : L) :
    let ext := D.clozelContinuousExtensionAtFiniteLevel C hpos L hL hLc f hf
    ext (y * ofFinite ℚ G k) = ext y := by
  dsimp only
  by_cases hy : y ∈ O
  · obtain ⟨j, hj, t, ht, rfl⟩ := (D.mem_clozelFiniteLevelOpenSubgroup C hpos L hL y).mp hy
    let j' : J := ⟨j, hj⟩
    let t' : L := ⟨t, ht⟩
    change D.clozelContinuousExtensionAtFiniteLevel C hpos L hL hLc f hf
        (((j' : Gₐ) * ofFinite ℚ G t') * ofFinite ℚ G k) =
      D.clozelContinuousExtensionAtFiniteLevel C hpos L hL hLc f hf
        ((j' : Gₐ) * ofFinite ℚ G t')
    rw [mul_assoc, ← map_mul, ← Subgroup.coe_mul,
      clozelContinuousExtensionAtFiniteLevel_mul, clozelContinuousExtensionAtFiniteLevel_mul]
  · have hk : ofFinite ℚ G k ∈ O := (show K ≤ (O).toSubgroup from le_sup_right)
      ⟨k, k.property, rfl⟩
    have h : y * ofFinite ℚ G k ∉ O := by
      intro hm
      have h := (O).mul_mem hm ((O).inv_mem hk)
      rw [mul_inv_cancel_right] at h
      exact hy h
    rw [D.clozelContinuousExtensionAtFiniteLevel_notMem C hpos L hL hLc f hf h,
      D.clozelContinuousExtensionAtFiniteLevel_notMem C hpos L hL hLc f hf hy]

/-- Left covariance under an intermediate element is preserved by the extension. -/
theorem clozelContinuousExtensionAtFiniteLevel_left
    (f : C(J, ℂ)) (hf : ∀ (j t : J), (t : Gₐ) ∈ K → f (j * t) = f j)
    (a : J) (c : ℂ)
    (hc : ∀ j : J, f (a * j) = c * f j) (y : Gₐ) :
    let ext := D.clozelContinuousExtensionAtFiniteLevel C hpos L hL hLc f hf
    ext ((a : Gₐ) * y) = c * ext y := by
  dsimp only
  by_cases hy : y ∈ O
  · obtain ⟨j, hj, t, ht, rfl⟩ := (D.mem_clozelFiniteLevelOpenSubgroup C hpos L hL y).mp hy
    let j' : J := ⟨j, hj⟩
    let t' : L := ⟨t, ht⟩
    change D.clozelContinuousExtensionAtFiniteLevel C hpos L hL hLc f hf
        ((a : Gₐ) * ((j' : Gₐ) * ofFinite ℚ G t')) =
      c * D.clozelContinuousExtensionAtFiniteLevel C hpos L hL hLc f hf
        ((j' : Gₐ) * ofFinite ℚ G t')
    rw [← mul_assoc, ← Subgroup.coe_mul, clozelContinuousExtensionAtFiniteLevel_mul,
      clozelContinuousExtensionAtFiniteLevel_mul]
    exact hc j'
  · have ha : (a : Gₐ) ∈ O := (show J ≤ (O).toSubgroup from le_sup_left) a.property
    have h : (a : Gₐ) * y ∉ O := by
      intro hm
      have h := (O).mul_mem ((O).inv_mem ha) hm
      rw [inv_mul_cancel_left] at h
      exact hy h
    rw [D.clozelContinuousExtensionAtFiniteLevel_notMem C hpos L hL hLc f hf h,
      D.clozelContinuousExtensionAtFiniteLevel_notMem C hpos L hL hLc f hf hy, mul_zero]

/-- The continuous map underlying a continuous covariant intermediate vector. -/
def clozelIntermediateContinuousMap (χ : Sₐ →ₜ* ℂˣ)
    (v : D.ClozelIntermediateContinuousFunctions χ) : C(J, ℂ) :=
  ⟨v.val.val, v.property⟩

/-- The extension of a continuous covariant intermediate vector preserves its
scalar character and its invariance under the principal similitudes. -/
theorem clozelContinuousExtensionAtFiniteLevel_covariant (χ : Sₐ →ₜ* ℂˣ)
    (v : D.ClozelIntermediateContinuousFunctions χ)
    (hv : ∀ (j t : J), (t : Gₐ) ∈ K →
      D.clozelIntermediateContinuousMap χ v (j * t) = D.clozelIntermediateContinuousMap χ v j)
    (s : Sₐ) (q : Γ) (y : Gₐ) :
    let F := D.clozelContinuousExtensionAtFiniteLevel C hpos L hL hLc
      (D.clozelIntermediateContinuousMap χ v) hv
    F (scalar s * (q : Gₐ) * y) = (χ s : ℂ) * F y := by
  let a := D.clozelIntermediateProduct ((s, q), 1)
  have ha : (a : Gₐ) = scalar s * (q : Gₐ) := by
    change (D.clozelIntermediateProduct ((s, q), 1) : Gₐ) = _
    rw [clozelIntermediateProduct_val, map_one, mul_one]
  have hc : ∀ j : J, D.clozelIntermediateContinuousMap χ v (a * j) =
      (χ s : ℂ) * D.clozelIntermediateContinuousMap χ v j :=
    fun j => v.val.property (s, q) j
  rw [← ha]
  exact D.clozelContinuousExtensionAtFiniteLevel_left C hpos L hL hLc
    (D.clozelIntermediateContinuousMap χ v) hv a (χ s : ℂ) hc y

end Langlands.Shimura.CentralSimpleUnitaryData
