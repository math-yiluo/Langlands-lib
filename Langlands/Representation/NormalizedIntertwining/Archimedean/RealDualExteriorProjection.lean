import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealCompactCentralProjection
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleBlockEmbedding

/-! # Isolating a two-block summand of a dual exterior translation -/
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
open private induced_adm from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentCompactBound

variable {N : ℕ} {B : BlockShape N} (π J : Blocks ℝ B) (s : Fin B.length → ℂ)
  {i j : Fin B.length} (p q : ℕ) (c : ℂ) (a : Fin (B.size i) → ℂ) (b : Fin (B.size j) → ℂ)
  (lam : Fin N → ℂ)

/-- The only supported bidegree and block characters above the ambient character
are the prescribed ones. -/
def DualExteriorIsolation (i j : Fin B.length) (a : Fin (B.size i) → ℂ)
    (b : Fin (B.size j) → ℂ) (lam : Fin N → ℂ) : Prop :=
  ∀ u v, u+v = p+q → ∀ (a' : Fin (B.size i) → ℂ) (b' : Fin (B.size j) → ℂ),
    realDiagonalShiftedSupport a' (s i) + realDiagonalShiftedSupport b' (s j) = (List.ofFn lam : Multiset ℂ) →
    DualExteriorSupport (π i) u c a' → DualExteriorSupport (π j) v c b' →
    u = p ∧ v = q ∧ dualExteriorCharacter a' = dualExteriorCharacter a ∧
      dualExteriorCharacter b' = dualExteriorCharacter b

local notation "F" => shiftedWedgePair N (p+q) c
local notation "W" => (((Block.KFinite (π i) : Type) ⊗[ℂ] (Block.KFinite (π j) : Type)) ⊗[ℂ] ModuleRep.Space F)
local instance projectionGroup : AddCommGroup W := tensorGroup π F i j

/-- With the first degree balanced by the trace shift, isolation and block
projections identify the whole projected induced tensor. -/
def RealDualExteriorProjection : Prop :=
  B.length = 2 → i < j → (B.size i : ℂ) * c = p →
  (∀ l, (J l).IsIrreducibleAdmissible) → Nontrivial (inducedKFinite J s) →
  HasSpecifiedInfinitesimalCharacter (glReal N) (realInducedPairModule J s).lieAction
    (dualExteriorCharacter lam) →
  RealSegmentCentralProjection (dualExteriorCharacter a) (realBlockPairModule (J i))
    (dualExteriorTensor (π i) p c) →
  RealSegmentCentralProjection (dualExteriorCharacter b) (realBlockPairModule (J j))
    (dualExteriorTensor (π j) q c) →
  DualExteriorIsolation π s p q c i j a b lam →
  RealSegmentCentralProjection (dualExteriorCharacter lam) (realInducedPairModule J s)
    (realInducedTensorModule π s F)

#check RealDualExteriorProjection

theorem realDualExteriorProjection : RealDualExteriorProjection π J s p q c a b lam := by
  intro hB hij hp hJ hn hχ hi hj hsep
  refine realCompactCentralProjection N _ _ _ ?_ ⟨hn,hχ,
    realDualExteriorLevi π J s p q c hB hij hp (realBlockTensorEmbedding_of_projection _ _ _ hi)
      (realBlockTensorEmbedding_of_projection _ _ _ hj)⟩ (induced_adm B J s hJ)
  obtain ⟨z,f,r,hz,hf,_,hrf,hfr,_⟩ := hi
  obtain ⟨w,g,t,hw,hg,_,htg,hgt,_⟩ := hj
  let k := (translationBlockSplit hij).dualInclusion p q
  have hc : ∀ l, l = i ∨ l = j := fun l => by omega
  let e := realLeviPairEquiv π hij.ne hc
  let e' := realLeviPairEquiv J hij.ne hc
  let d := realDiagonalTensorEquiv π F i j hij.ne hc
  let _ := (realShiftedWedgeModule N (p+q) c).1
  obtain ⟨hlow,hhigh⟩ := dualExterior_signed π hij (p+q) c hB p hp
  refine realInducedSignedGrades π s F (dualExteriorCharacter lam) (realDiagonalTensorAction π s F i j)
    d.toLinearMap J s (realLeviTensorInjection e e' f g k) hB d.injective
    (realDiagonalTensorAction_spec π s F i j hij.ne hc) hlow hhigh
    (realLeviTensorInjection_injective e e' f g k
      (Function.LeftInverse.injective (g := r) (fun x => DFunLike.congr_fun hrf x))
      (Function.LeftInverse.injective (g := t) (fun x => DFunLike.congr_fun htg x))
      (translationBlockSplit hij).dualInclusion_injective)
    (realLeviTensorInjection_degree e e' f g k _ ?_) ?_ ?_
  · intro y
    dsimp only [k]
    rw [dualExterior_grade hB hij,hp,sub_self,zero_smul]
  · intro u y
    exact realLeviTensorInjection_compact e e' f g k _ _ _ _ _ _ _ _ _
      ((realLeviPairEquiv_actions π hij.ne hc).1 u) ((realLeviPairEquiv_actions J hij.ne hc).1 u)
      (hf.1 (realCompactMap _ (realCompactBlock u i))) (hg.1 (realCompactMap _ (realCompactBlock u j)))
      (dualExterior_compact hij p q c u) y
  · let T : Submodule ℂ W := LinearMap.range
      ((realDiagonalAttach k (π i).KFinite (π j).KFinite).comp (TensorProduct.map f g))
    suffices ∃ y : (glReal N).envelopingCenter, dualExteriorCharacter lam y = 1 ∧
        ∀ x, lift ℂ (realDiagonalTensorAction π s F i j) (realInducedCenterProjection B y).val x ∈ T by
      obtain ⟨y,hy,hyT⟩ := this
      exact ⟨y,hy,fun x => (separated_range e e' f g k _).mpr (hyT (d x))⟩
    apply realDualExteriorImage π s hij (p+q) c T lam hc
    intro u v huv a' b' hab ha hb
    obtain ⟨rfl,rfl,ea,eb⟩ := hsep u v huv a' b' hab ha hb
    refine ⟨z,w,by rw [ea,hz]; exact one_ne_zero,by rw [eb,hw]; exact one_ne_zero,fun x y => ?_⟩
    refine ⟨r x ⊗ₜ[ℂ] t y,?_⟩
    rw [LinearMap.comp_apply,TensorProduct.map_tmul,← hfr,← hgt]
    rfl

end Langlands.NormalizedIntertwining.Archimedean
