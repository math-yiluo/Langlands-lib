import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorLevi
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalAttachAction
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealExteriorSignedGrades
import Langlands.Representation.RealReductive.KTypeDifferential

/-! # Separating the bidegrees of one dual exterior power -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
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
open private join_eq from Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorSplit
open private finite_grades from Langlands.Representation.NormalizedIntertwining.Archimedean.RealExteriorSignedGrades
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} {B : BlockShape N} (π : Blocks ℝ B) (s : Fin B.length → ℂ)
  {i j : Fin B.length} (hij : i < j) (r : ℕ) (c : ℂ)
local notation "F" => shiftedWedgePair N r c
local notation "D" => realFactorAction π F (realFirstProjector B)
local notation "G" => realDiagonalTensorAction π s F i j
local notation "W" => (((Block.KFinite (π i) : Type) ⊗[ℂ] (Block.KFinite (π j) : Type)) ⊗[ℂ] ModuleRep.Space F)
local notation "M" => blockRanks B Unit
local notation "L" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ M))

include hij in
theorem dualExterior_signed (hB : B.length = 2) (t : ℕ) (ht : (B.size i : ℂ) * c = t) :
    (∃ n : ℕ, realNegativeTail D n = ⊤) ∧ (∃ m : ℕ, realGradeTail D (m+1) = ⊥) := by
  let d := translationBlockSplit hij
  have hw (v : Langlands.Archimedean.JacquetTranslation.Sub N r) : ∃ w : ℤ,
      (F).lieAction (realBlockDirection (realFirstProjector B)) (dualBasis N r v) =
        (w : ℂ) • dualBasis N r v := by
    obtain ⟨p,q,rfl,x,y,h⟩ := join_eq d (translationBlockSplit_covers hij (fun k => by omega)) v
    change d.join x y = v at h
    subst v
    refine ⟨(t : ℤ) - p,?_⟩
    rw [← d.dualInclusion_basis,dualExterior_grade hB hij,ht,Int.cast_sub,Int.cast_natCast,
      Int.cast_natCast]
  choose w hw using hw
  refine finite_grades («M» := ↥(kFiniteLeviProduct π)) (dualBasis N r) w D ?_
  intro x v
  rw [realFactorAction,LinearMap.lTensor_tmul,hw,TensorProduct.tmul_smul]

local instance exteriorGroup : AddCommGroup W := tensorGroup π F i j

/-- Attach the selected bidegree to the two inducing spaces. -/
def dualExteriorAttach {p q : ℕ} (e : p+q = r) :=
  realDiagonalAttach ((translationBlockSplit hij).dualInclusionAt e) (π i).KFinite (π j).KFinite

theorem dualExteriorAttach_span (hc : ∀ k, k = i ∨ k = j) (S : Submodule ℂ W)
    (h : ∀ p q (e : p+q = r), LinearMap.range (dualExteriorAttach π hij r e) ≤ S) : S = ⊤ := by
  apply top_unique
  intro z hz
  clear hz
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact S.add_mem hx hy
  | tmul x y =>
    let f := TensorProduct.mk ℂ (↥(π i).KFinite ⊗[ℂ] ↥(π j).KFinite) (dualWedge N r) x
    have hs : S.comap f = ⊤ := by
      apply (translationBlockSplit hij).dualInclusion_span (translationBlockSplit_covers hij hc)
      intro p q e _ hu
      obtain ⟨u,rfl⟩ := hu
      apply h p q e
      let g := TensorProduct.tensorTensorTensorComm ℂ ↥(π i).KFinite (dualWedge (B.size i) p)
        ↥(π j).KFinite (dualWedge (B.size j) q)
      refine ⟨g.symm (x ⊗ₜ[ℂ] u),?_⟩
      change TensorProduct.map LinearMap.id ((translationBlockSplit hij).dualInclusionAt e)
        (g (g.symm _)) = x ⊗ₜ[ℂ] _
      rw [LinearEquiv.apply_symm_apply,TensorProduct.map_tmul,LinearMap.id_apply]
    exact (show y ∈ S.comap f by rw [hs]; exact Submodule.mem_top)

theorem dualExteriorAttach_stable (hc : ∀ k, k = i ∨ k = j) (p q : ℕ) (e : p+q = r)
    (y : L) (x : W) (hx : x ∈ LinearMap.range (dualExteriorAttach π hij r e)) :
    lift ℂ G y.val x ∈ LinearMap.range (dualExteriorAttach π hij r e) := by
  subst r
  let f := realDiagonalAttach ((translationBlockSplit hij).dualInclusion p q) (π i).KFinite (π j).KFinite
  refine lift_apply_mem (realDiagonalTensorAction π s (shiftedWedgePair N (p+q) c) i j)
    (LinearMap.range f) ?_ y.val hx
  rintro X _ ⟨z,rfl⟩
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add]; exact (LinearMap.range f).add_mem ha hb
  | tmul a b =>
    rw [realDiagonalAttach_action π s i j (shiftedWedgePair _ p c) (shiftedWedgePair _ q c)
      (shiftedWedgePair N (p+q) c) ((translationBlockSplit hij).dualInclusion p q)
      (dualExterior_diagonal hij hc p q c) X a b]
    exact (LinearMap.range f).add_mem ((LinearMap.range f).add_mem
      ((LinearMap.range f).smul_mem _ ⟨_,rfl⟩) ⟨_,rfl⟩) ⟨_,rfl⟩

/-- A separate central image bound on each bidegree gives a single bound on
all coefficients at the same Levi character. -/
def RealDualExteriorDegrees (ν : L →ₐ[ℂ] ℂ) (T : Submodule ℂ W) : Prop :=
  (∀ k, k = i ∨ k = j) →
  (∀ p q (e : p+q = r), ∃ y : L, ν y ≠ 0 ∧ ∀ x,
    lift ℂ G y.val (dualExteriorAttach π hij r e x) ∈ T) →
  ∃ y : L, ν y ≠ 0 ∧ ∀ x, lift ℂ G y.val x ∈ T

theorem realDualExteriorDegrees (ν : L →ₐ[ℂ] ℂ) (T : Submodule ℂ W) :
    RealDualExteriorDegrees π s hij r c ν T := by
  classical
  intro hc h
  let b (a : Fin (r+1)) := r - a.val
  have hb (a : Fin (r+1)) : a.val + b a = r := Nat.add_sub_of_le (by omega)
  choose y hy hT using fun a => h _ _ (hb a)
  let A := (lift ℂ G).comp (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ M))).val
  refine ⟨∏ a, y a,by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun a _ => hy a,?_⟩
  have ht : T.comap (A (∏ a, y a)) = ⊤ := by
    apply dualExteriorAttach_span π hij r c hc
    intro p q e x hx
    obtain ⟨a,rfl,rfl⟩ : ∃ a : Fin (r+1), a.val = p ∧ b a = q := by
      refine ⟨⟨p,by omega⟩,rfl,?_⟩
      change r - p = q
      omega
    rw [Submodule.mem_comap,← Finset.mul_prod_erase _ _ (Finset.mem_univ a),map_mul,Module.End.mul_apply]
    obtain ⟨w,hw⟩ := dualExteriorAttach_stable π s hij r c hc _ _ (hb a)
      (∏ l ∈ Finset.univ.erase a, y l) x hx
    have he := hT a w
    rw [hw] at he
    exact he
  exact fun x => (show x ∈ T.comap (A (∏ a, y a)) by rw [ht]; exact Submodule.mem_top)

#check RealDualExteriorDegrees
end Langlands.NormalizedIntertwining.Archimedean
