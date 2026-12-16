import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorSupport
import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentBottomFusion
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Two simultaneous support conditions on a centered segment -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric LeviTensor Langlands.Automorphic
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean.Kostant
open HighestStep TranslationSplit UniversalEnvelopingAlgebra
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
open Langlands.LocalFactor.Archimedean
open private bottomFusionRank from Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentBottomFusion
open private topFusionRank from Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentTopFusion

/-- A decomposition into two supported parameters after the indicated shifts. -/
def DualExteriorCut {n m : ℕ} (X : Block ℝ n) (Y : Block ℝ m) (s t : ℂ)
    (r : ℕ) (c : ℂ) (l : Multiset ℂ) : Prop :=
  ∃ (p q : ℕ) (a : Fin n → ℂ) (b : Fin m → ℂ), p+q = r ∧
    realDiagonalShiftedSupport a s + realDiagonalShiftedSupport b t = l ∧
    DualExteriorSupport X p c a ∧ DualExteriorSupport Y q c b

variable {N : ℕ} {B : BlockShape N} {J : Block ℝ N} {r : ℕ} {c : ℂ} {lam : Fin N → ℂ}

theorem dualExteriorCut_of_quotient (π : Blocks ℝ B) (s : Fin B.length → ℂ)
    (hB : B.length = 2) {i j : Fin B.length} (hij : i < j)
    (f : coefficientIntertwiners (inducedRep π s) (inducedLie π s) J.gkRep J.gkLie)
    (hf : Function.Surjective f.val) (h : DualExteriorSupport J r c lam) :
    DualExteriorCut (π i) (π j) (s i) (s j) r c (List.ofFn lam) := by
  apply realDualExteriorSupport π s r c lam hB hij
  intro z hz
  apply h z
  let F := shiftedWedgePair N r c
  have hq : (realInducedPairModule π s).Intertwines (realBlockPairModule J) f.val := by
    obtain ⟨hk,hl⟩ := mem_coefficientIntertwiners.mp f.property
    exact ⟨fun _ _ => hk _ _,fun _ _ => hl _ _⟩
  have ht : (realInducedTensorModule π s F).Intertwines (dualExteriorTensor J r c)
      (f.val.rTensor F.Space) := ModuleRep.tensorProduct_intertwines hq
  intro x
  obtain ⟨y,rfl⟩ := LinearMap.rTensor_surjective F.Space hf x
  rw [← lift_apply_map_of_intertwines _ _ _ (fun X v => ht.2 X v),hz,map_zero]

private theorem cut_congr {n m n' m' : ℕ} {X : Block ℝ n} {Y : Block ℝ m}
    {X' : Block ℝ n'} {Y' : Block ℝ m'} {s t : ℂ} {l : Multiset ℂ}
    (e : n = n') (e' : m = m') (hx : HEq X X') (hy : HEq Y Y')
    (h : DualExteriorCut X Y s t r c l) : DualExteriorCut X' Y' s t r c l := by
  cases e
  cases e'
  cases eq_of_heq hx
  cases eq_of_heq hy
  exact h

/-- Split the centered segment once at each end. Both decompositions use the
same shorter quotient, but the exterior degrees in the two cuts may differ. -/
def RealDualExteriorCuts : Prop :=
  ∀ {N n k : ℕ} (δ : Block ℝ (n+1)) (I : Block ℝ ((k+1)*(n+1))) (J : Block ℝ N)
    (hn : (k+1+1)*(n+1) = N),
    (δ.IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem δ t) →
    IsSegmentQuotient I δ k n.succ_pos rfl (-(k : ℝ)/2) →
    IsSegmentQuotient J δ (k+1) n.succ_pos hn (-((k+1 : ℕ) : ℝ)/2) →
    ∀ (r : ℕ) (c : ℂ) (lam : Fin N → ℂ), DualExteriorSupport J r c lam →
    DualExteriorCut I δ (1/2) (-((k+1 : ℕ) : ℂ)/2) r c (List.ofFn lam) ∧
    DualExteriorCut δ I (((k+1 : ℕ) : ℂ)/2) (-(1/2)) r c (List.ofFn lam)

#check RealDualExteriorCuts

theorem realDualExteriorCuts : RealDualExteriorCuts := by
  intro N n k δ I J hn hδ hI hJ r c lam hs
  constructor
  · have hr := (bottomFusionRank n k).symm.trans hn
    cases hr
    obtain ⟨f,hf⟩ := centeredSegmentBottomFusion.1 n k δ I J hδ hI hJ
    have h := dualExteriorCut_of_quotient (segmentBottomFusionBlocks I δ) (segmentBottomFusionParameter k)
      rfl (i := (0 : Fin 2)) (j := (1 : Fin 2)) (show (0 : Fin 2) < 1 by decide) f hf hs
    change DualExteriorCut I (cast (congrArg (Block ℝ) (Nat.one_mul (n+1)).symm) δ) (1/2)
      ((-(((k+1 : ℕ) : ℝ)/2) : ℝ) : ℂ) r c _ at h
    rw [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat,← neg_div] at h
    exact cut_congr rfl (Nat.one_mul _) HEq.rfl (cast_heq _ _) h
  · have hr := (topFusionRank n k).symm.trans hn
    cases hr
    obtain ⟨f,hf⟩ := centeredSegmentTopFusion.1 n k δ I J hδ hI hJ
    have h := dualExteriorCut_of_quotient (segmentTopFusionBlocks δ I) (segmentTopFusionParameter k)
      rfl (i := (0 : Fin 2)) (j := (1 : Fin 2)) (show (0 : Fin 2) < 1 by decide) f hf hs
    change DualExteriorCut (cast (congrArg (Block ℝ) (Nat.one_mul (n+1)).symm) δ) I
      (((((k+1 : ℕ) : ℝ)/2) : ℝ) : ℂ) (-(1/2)) r c _ at h
    rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat] at h
    exact cut_congr (Nat.one_mul _) rfl (cast_heq _ _) HEq.rfl h

end Langlands.NormalizedIntertwining.Archimedean
