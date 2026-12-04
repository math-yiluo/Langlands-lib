import Langlands.Geometry.Building.KPMoyPrasadRootLattice
import Langlands.Geometry.Building.MultipliableRootBlockCentralSplitting
import Langlands.Geometry.Building.UnramifiedRootBlockCoordinates
import Langlands.Geometry.Building.UnramifiedRootBlockLattice
import Langlands.BruhatTits.IntegralModels.MultipliableRootBlockTransitions

/-! # The central product comparison on a multipliable root block -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096

namespace Langlands.Geometry.Building.MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment)

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

/-- The higher positive multiples of the first root are excluded by the relative root system. -/
theorem rootBlock_noHigherMultiples (a : B.IndivisibleRoot) :
    ∀ n : ℕ, 3 ≤ n → n • a.1.val ∉ relativeRoots B.i :=
  fun _ hn =>
    (relativeRootSystem K H B.isConnectedReductive B.S B.i B.isMaximalSplitTorus).nsmul_not_mem_of_three_le
      a.1.property hn

/-- The point-to-tangent coordinate on the doubled root of an indivisible root block. -/
def moyPrasadDoubleVectorLie (a : B.IndivisibleRoot) : rationalPoints H → GenericLie O H :=
  letI : Smooth H.X.hom := B.isConnectedReductive.smooth
  rootVectorLie B.i B.isMaximalSplitTorus.1.1
    (B.isMaximalSplitTorus.1.1.nsmul_ne_zero a.1.property.1 (by decide : (2 : ℕ) ≠ 0))
    (hasNoHigherRoots_two_nsmul (B.rootBlock_noHigherMultiples a)) O

set_option maxHeartbeats 1400000 in
/-- For a multipliable root the comparison given by the intrinsic vector coordinates
is surjective, has the deeper root block as kernel, and evaluates on any factorization. -/
theorem exists_moyPrasadRootHom_on_products (a : B.IndivisibleRoot)
    (ha : 2 • a.1.val ∈ relativeRoots B.i) (r s : ℝ≥0) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (P : ValuedUnitaryRootGroupCoordinates B a.1) (hP : P.IsDoubleRootCentral) :
    ∃ θV : rationalPoints H → GenericLie O H,
      IsBlockVectorLie B.i a.1.val O θV ∧
      (∀ v ∈ B.filtration x a.1.val r, ∀ w ∈ B.filtration x (2 • a.1.val) r,
        θV v + B.moyPrasadDoubleVectorLie a w ∈ B.moyPrasadRootBlockLie hT x a r) ∧
      HasMoyPrasadQuotientIsoOnProducts (B.filtration x a.1.val r)
        (B.filtration x (2 • a.1.val) r) (B.rootBlockSubgroup x r a.1)
        (B.rootBlockSubgroup x s a.1) (B.moyPrasadRootBlockLie hT x a r).toAddSubgroup
        (B.moyPrasadRootBlockLie hT x a s).toAddSubgroup θV (B.moyPrasadDoubleVectorLie a) := by
  let hS := B.isMaximalSplitTorus.1.1
  let h₂₀ := hS.nsmul_ne_zero a.1.property.1 (by decide : (2 : ℕ) ≠ 0)
  let hhigh := B.rootBlock_noHigherMultiples a
  let h₂high := hasNoHigherRoots_two_nsmul hhigh
  let : Smooth H.X.hom := B.isConnectedReductive.smooth
  let : IsAffineHom P.weilGroup.X.hom := (P.blockModel x 0).generic_isAffineHom
  choose N hNs hNc hpts hNcong using fun t : ℝ≥0 =>
    P.exists_blockModel hP ha (MaximalUnramified.valuationSubring_eq F) x P.inclusion
      P.isRootSubgroup t
  clear hNc hNcong
  obtain ⟨θV, hV, hlie⟩ := B.exists_blockVectorLie_of_models a.1 hhigh P.isRootSubgroup x N
    hNs hpts
  let θW := B.moyPrasadDoubleVectorLie a
  let A (t : ℝ≥0) := B.filtration x a.1.val t
  let C (t : ℝ≥0) := B.filtration x (2 • a.1.val) t
  let U := rootGroupPoints B.i a.1.val
  let W := rootGroupPoints B.i (2 • a.1.val)
  let L (t : ℝ≥0) := (B.moyPrasadRootBlockLie hT x a t).toAddSubgroup
  have hH (t : ℝ≥0) (g : rationalPoints H) :
      g ∈ B.rootBlockSubgroup x t a.1 ↔ ∃ v ∈ A t, ∃ w ∈ C t, v * w = g := by
    rw [mem_rootBlockSubgroup_iff_of_points B x t a.1 _ (hpts t),
      KPApartmentData.mem_filtrationBlock, B.apartment.doubleFiltration_of_mem x _ _ ha]
  have hL (t : ℝ≥0) (X : GenericLie O H) :
      X ∈ L t ↔ ∃ v ∈ A t, ∃ w ∈ C t, θV v + θW w = X := by
    have heq : (N t).integralPoints.map (rationalPoints.map P.inclusion) =
        B.rootBlockSubgroup x t a.1 := by
      change _ = Subgroup.closure _
      rw [← hpts t, Subgroup.closure_eq]
    change X ∈ B.moyPrasadRootBlockLie hT x a t ↔ _
    rw [← B.map_lieLattice_eq_moyPrasadRootBlockLie hT x a t P.isRootSubgroup (N t)
      (hNs t) heq, hlie, B.apartment.doubleFiltration_of_mem x _ _ ha]
    exact Iff.rfl
  have hcomm (w : rationalPoints H) (hw : w ∈ W) (v : rationalPoints H) (hv : v ∈ U) :
      Commute w v :=
    double_subgroup_commute_of_noHigherRoots semigroupRealization semigroupCommutator
      cyclicRootFunctorComparison B.isConnectedReductive.smooth hS B.i a.1.property.1 hhigh
      (Over.mk (𝟙 _)) w v hw hv
  have hcast : (s : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hs
  have hint (g : rationalPoints H) (hg : g ∈ A r) (hw : g ∈ W) : g ∈ C s :=
    B.apartment.filtration_antitone x _ hcast
      (B.mem_doubleFiltration_of_mem_filtration a.1 ha x hg hw)
  have hdisj (v : rationalPoints H) (hv : v ∈ U) (w : rationalPoints H) (hw : w ∈ W)
      (hzero : θV v + θW w = 0) : θW w = 0 := by
    let e := GenericLie.equiv O H
    have hz : e (θV v) + e (θW w) = 0 := by
      rw [← map_add, hzero, map_zero]
    have hVw : e (θW w) ∈ weightSpace B.i a.1.val := by
      rw [eq_neg_of_add_eq_zero_right hz]
      exact (weightSpace B.i a.1.val).neg_mem (hV.2.2 v hv).1
    have hWw : e (θW w) ∈ weightSpace B.i (2 • a.1.val) :=
      rootVectorLie_mem_weightSpace B.i hS h₂₀ h₂high O hw
    apply e.injective
    rw [map_zero]
    exact (Submodule.mem_bot K).mp ((disjoint_weightSpace_two_nsmul hS B.i a.1.property.1).le_bot
      ⟨hVw, hWw⟩)
  have hle : (r : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hrs
  refine ⟨θV, hV, (fun v hv w hw => (hL r _).2 ⟨v, hv, w, hw, rfl⟩),
    hasMoyPrasadQuotientIsoOnProducts_of_centralProduct
    (U := U) (W := W) (A₁ := A r) (A₂ := A s) (B₁ := C r) (B₂ := C s)
    (H₁ := B.rootBlockSubgroup x r a.1) (H₂ := B.rootBlockSubgroup x s a.1)
    (g₁ := L r) (g₂ := L s) θV θW (B.filtration_le_rootGroup x _ _)
    (B.apartment.filtration_antitone x _ hle) (B.filtration_le_rootGroup x _ _)
    (B.apartment.filtration_antitone x _ hle) hcomm hint hV.1 hV.2.1 ?_ ?_ hdisj
    (hH r) (hH s) (hL r) (hL s)⟩
  · intro g hg w hw
    exact rootVectorLie_mul B.i hS h₂₀ h₂high O hg hw
  · intro g hg hz
    exact (rootVectorLie_eq_zero_iff B.i hS h₂₀ h₂high O hg).1 hz

end Langlands.Geometry.Building.MaximalUnramified.BuildingData
