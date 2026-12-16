import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorZero

/-! # Compact bound for exterior translation on the first of two real blocks -/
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
open private separated_range from Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalFactorImage


private theorem unchanged_compact {n : ℕ} (X Y : Block ℝ n) (h : X = Y) (c : ℂ) :
    ∃ g : Y.KFinite →ₗ[ℂ] ↥X.KFinite ⊗[ℂ] (shiftedWedgePair n 0 c).Space,
      Function.Bijective g ∧ ∀ (k : unitaryCompact ℝ n) v,
      g (Y.gkRep (unitaryCompactMatrix ℝ n k) v) = TensorProduct.map
        (X.gkRep (unitaryCompactMatrix ℝ n k)) ((shiftedWedgePair n 0 c).groupAction (realCompactMap n k)) (g v) := by
  subst Y
  obtain ⟨g,hg,hk,_⟩ := realDualExteriorZero X c
  exact ⟨g,hg,hk⟩

variable {N : ℕ} {B : BlockShape N} (π J : Blocks ℝ B) (s x : Fin B.length → ℂ)
  {i j : Fin B.length} (p : ℕ) (c : ℂ) (a : Fin (B.size i) → ℂ) (lam : Fin N → ℂ)

/-- Among supported splittings of the total character, only the degree and
character of the first block need to be identified. -/
def DualExteriorFirstIsolation (i j : Fin B.length) (a : Fin (B.size i) → ℂ) (lam : Fin N → ℂ) : Prop :=
  ∀ u v, u+v = p → ∀ (a' : Fin (B.size i) → ℂ) (b' : Fin (B.size j) → ℂ),
    realDiagonalShiftedSupport a' (s i) + realDiagonalShiftedSupport b' (s j) = (List.ofFn lam : Multiset ℂ) →
    DualExteriorSupport (π i) u c a' → DualExteriorSupport (π j) v c b' →
    u = p ∧ dualExteriorCharacter a' = dualExteriorCharacter a
#check DualExteriorFirstIsolation

local notation "F" => shiftedWedgePair N p c
local notation "W" => (((Block.KFinite (π i) : Type) ⊗[ℂ] (Block.KFinite (π j) : Type)) ⊗[ℂ] ModuleRep.Space F)
local instance firstGroup : AddCommGroup W := tensorGroup π F i j

/-- With degree balanced on the first block and the second block unchanged,
the single projection and first-block isolation imply the compact bound. -/
def RealDualExteriorBound : Prop :=
  B.length = 2 → i < j → (B.size i : ℂ) * c = p → π j = J j →
  RealSegmentCentralProjection (dualExteriorCharacter a) (realBlockPairModule (J i))
    (dualExteriorTensor (π i) p c) →
  DualExteriorFirstIsolation π s p c i j a lam →
  RealSegmentCompactBound (dualExteriorCharacter lam) (realInducedTensorModule π s F) (realInducedPairModule J x)

#check RealDualExteriorBound

theorem realDualExteriorBound : RealDualExteriorBound π J s x (j := j) p c a lam := by
  intro hB hij hp hj hi hsep
  obtain ⟨z,f,r,hz,hf,_,hrf,hfr,_⟩ := hi
  obtain ⟨g,hg,hgK⟩ := unchanged_compact _ _ hj c
  let k := (translationBlockSplit hij).dualInclusion p 0
  have hc : ∀ l, l = i ∨ l = j := fun l => by omega
  let e := realLeviPairEquiv π hij.ne hc
  let e' := realLeviPairEquiv J hij.ne hc
  let d := realDiagonalTensorEquiv π F i j hij.ne hc
  let _ := (realShiftedWedgeModule N p c).1
  obtain ⟨hlow,hhigh⟩ := dualExterior_signed π hij p c hB p hp
  refine realInducedSignedGrades π s F (dualExteriorCharacter lam) (realDiagonalTensorAction π s F i j)
    d.toLinearMap J x (realLeviTensorInjection e e' f g k) hB d.injective
    (realDiagonalTensorAction_spec π s F i j hij.ne hc) hlow hhigh
    (realLeviTensorInjection_injective e e' f g k
      (Function.LeftInverse.injective (g := r) (fun x => DFunLike.congr_fun hrf x))
      hg.1
      (translationBlockSplit hij).dualInclusion_injective)
    (realLeviTensorInjection_degree e e' f g k _ ?_) ?_ ?_
  · intro y
    have hd := dualExterior_grade hB hij p 0 c y
    rw [hp,sub_self,zero_smul] at hd
    exact hd
  · intro u y
    exact realLeviTensorInjection_compact e e' f g k _ _ _ _ _ _ _ _ _
      ((realLeviPairEquiv_actions π hij.ne hc).1 u) ((realLeviPairEquiv_actions J hij.ne hc).1 u)
      (hf.1 (realCompactMap _ (realCompactBlock u i))) (hgK (realCompactBlock u j))
      (dualExterior_compact hij p 0 c u) y
  · let T : Submodule ℂ W := LinearMap.range
      ((realDiagonalAttach k (π i).KFinite (π j).KFinite).comp (TensorProduct.map f g))
    suffices ∃ y : (glReal N).envelopingCenter, dualExteriorCharacter lam y = 1 ∧
        ∀ x, lift ℂ (realDiagonalTensorAction π s F i j) (realInducedCenterProjection B y).val x ∈ T by
      obtain ⟨y,hy,hyT⟩ := this
      exact ⟨y,hy,fun x => (separated_range e e' f g k _).mpr (hyT (d x))⟩
    apply realDualExteriorImage π s hij p c T lam hc
    intro u v huv a' b' hab ha hb
    obtain ⟨hu,ea⟩ := hsep u v huv a' b' hab ha hb
    have hv : v = 0 := by omega
    subst v u
    refine ⟨z,1,by rw [ea,hz]; exact one_ne_zero,by rw [map_one]; exact one_ne_zero,fun y w => ?_⟩
    obtain ⟨t,ht⟩ := hg.2 (lift ℂ (dualExteriorTensor (π j) 0 c).lieAction
      (1 : (glReal (B.size j)).envelopingCenter).val w)
    refine ⟨r y ⊗ₜ[ℂ] t,?_⟩
    rw [← hfr,← ht]
    rfl

end Langlands.NormalizedIntertwining.Archimedean
