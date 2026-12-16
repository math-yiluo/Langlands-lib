import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorDegrees

/-! # Recovering an ambient central image from two block spectra -/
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

abbrev dualExteriorCharacter {n : ℕ} (a : Fin n → ℂ) :=
  realPairedNormalizedCharacter (Equiv.refl _) (fun _ => rfl) a

abbrev dualExteriorTensor {n : ℕ} (X : Block ℝ n) (p : ℕ) (c : ℂ) :=
  (realBlockPairModule X).tensorProduct (shiftedWedgePair n p c)
    (fun _ _ h => (show (glReal n).IsPairTangent _ _ from h).1)

/-- A character is in the central support when it vanishes on every central
annihilator of the tensor. -/
def DualExteriorSupport {n : ℕ} (X : Block ℝ n) (p : ℕ) (c : ℂ) (a : Fin n → ℂ) : Prop :=
  ∀ z : (glReal n).envelopingCenter,
    (∀ x, lift ℂ (dualExteriorTensor X p c).lieAction z.val x = 0) → dualExteriorCharacter a z = 0

variable {N : ℕ} {B : BlockShape N} (π : Blocks ℝ B) (s : Fin B.length → ℂ)
  {i j : Fin B.length} (hij : i < j) (r : ℕ) (c : ℂ)
local notation "F" => shiftedWedgePair N r c
local notation "G" => realDiagonalTensorAction π s F i j
local notation "W" => (((Block.KFinite (π i) : Type) ⊗[ℂ] (Block.KFinite (π j) : Type)) ⊗[ℂ] ModuleRep.Space F)
local notation "M" => blockRanks B Unit
local notation "L" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ M))
local instance imageGroup : AddCommGroup W := tensorGroup π F i j

private theorem dualExterior_product (hc : ∀ k, k = i ∨ k = j)
    {p q : ℕ} (e : p+q = r) (z : (glReal (B.size i)).envelopingCenter)
    (w : (glReal (B.size j)).envelopingCenter)
    (x : (dualExteriorTensor (π i) p c).Space) (y : (dualExteriorTensor (π j) q c).Space) :
    lift ℂ G (realDiagonalBlockCenter B s i z * realDiagonalBlockCenter B s j w).val
      (dualExteriorAttach π hij r e (x ⊗ₜ[ℂ] y)) =
    dualExteriorAttach π hij r e (lift ℂ (dualExteriorTensor (π i) p c).lieAction z.val x ⊗ₜ[ℂ]
      lift ℂ (dualExteriorTensor (π j) q c).lieAction w.val y) := by
  subst r
  let E := shiftedWedgePair (B.size i) p c
  let H := shiftedWedgePair (B.size j) q c
  let U := shiftedWedgePair N (p+q) c
  let k := (translationBlockSplit hij).dualInclusion p q
  have hk := dualExterior_diagonal hij hc p q c
  rw [Subalgebra.coe_mul,map_mul,Module.End.mul_apply]
  exact (congrArg (lift ℂ (realDiagonalTensorAction π s U i j) (realDiagonalBlockCenter B s i z).val)
    (realDiagonalAttach_center_right π s i j E H U k hk hij.ne w x y)).trans
      (realDiagonalAttach_center_left π s i j E H U k hk hij.ne z x _)


/-- Only the parameters in both block supports need an image calculation. -/
def DualExteriorLocalImage (hij : i < j) (T : Submodule ℂ W) {p q : ℕ} (e : p+q = r) (a : Fin (B.size i) → ℂ)
    (b : Fin (B.size j) → ℂ) : Prop :=
  ∃ (z : (glReal (B.size i)).envelopingCenter) (w : (glReal (B.size j)).envelopingCenter),
    dualExteriorCharacter a z ≠ 0 ∧ dualExteriorCharacter b w ≠ 0 ∧
    ∀ (x : (dualExteriorTensor (π i) p c).Space) (y : (dualExteriorTensor (π j) q c).Space),
      dualExteriorAttach π hij r e
      (lift ℂ (dualExteriorTensor (π i) p c).lieAction z.val x ⊗ₜ[ℂ]
       lift ℂ (dualExteriorTensor (π j) q c).lieAction w.val y) ∈ T
#check DualExteriorLocalImage

private theorem dualExteriorLocalImage_of_support (T : Submodule ℂ W) {p q : ℕ} (e : p+q = r)
    (a : Fin (B.size i) → ℂ) (b : Fin (B.size j) → ℂ)
    (h : DualExteriorSupport (π i) p c a → DualExteriorSupport (π j) q c b →
      DualExteriorLocalImage π r c hij T e a b) : DualExteriorLocalImage π r c hij T e a b := by
  by_cases ha : DualExteriorSupport (π i) p c a
  · by_cases hb : DualExteriorSupport (π j) q c b
    · exact h ha hb
    · unfold DualExteriorSupport at hb
      push Not at hb
      obtain ⟨w,hw,hn⟩ := hb
      refine ⟨1,w,by rw [map_one]; exact one_ne_zero,hn,fun x y => ?_⟩
      rw [hw,TensorProduct.tmul_zero,map_zero]
      exact T.zero_mem
  · unfold DualExteriorSupport at ha
    push Not at ha
    obtain ⟨z,hz,hn⟩ := ha
    refine ⟨z,1,hn,by rw [map_one]; exact one_ne_zero,fun x y => ?_⟩
    rw [hz,TensorProduct.zero_tmul,map_zero]
    exact T.zero_mem

private theorem dualExteriorLocalImage_apply (T : Submodule ℂ W) (hc : ∀ k, k = i ∨ k = j)
    {p q : ℕ} (e : p+q = r) (μ : ∀ k, Fin (M k) → ℂ)
    (h : DualExteriorLocalImage π r c hij T e (realDiagonalBlockParameter B s i μ)
      (realDiagonalBlockParameter B s j μ)) :
    ∃ y : L, matrixLeviDiagonalCharacter M μ y ≠ 0 ∧ ∀ x,
      lift ℂ G y.val (dualExteriorAttach π hij r e x) ∈ T := by
  obtain ⟨z,w,hz,hw,hT⟩ := h
  refine ⟨realDiagonalBlockCenter B s i z * realDiagonalBlockCenter B s j w,?_,?_⟩
  · rw [map_mul]
    exact mul_ne_zero ((DFunLike.congr_fun (realDiagonalBlockCenter_character B s i μ
        (Equiv.refl _) (fun _ => rfl)) z).trans_ne hz)
      ((DFunLike.congr_fun (realDiagonalBlockCenter_character B s j μ (Equiv.refl _)
        (fun _ => rfl)) w).trans_ne hw)
  · intro u
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add]; exact T.add_mem hx hy
    | tmul x y =>
      rw [dualExterior_product π s hij r c hc e z w x y]
      exact hT x y

/-- The central image condition on a diagonal tensor follows by checking the
two block tensors only over decompositions of the target support. -/
def RealDualExteriorImage (T : Submodule ℂ W) (lam : Fin N → ℂ) : Prop :=
  (∀ k, k = i ∨ k = j) →
  (∀ p q (e : p+q = r) (a : Fin (B.size i) → ℂ) (b : Fin (B.size j) → ℂ),
    realDiagonalShiftedSupport a (s i) + realDiagonalShiftedSupport b (s j) = (List.ofFn lam : Multiset ℂ) →
    DualExteriorSupport (π i) p c a → DualExteriorSupport (π j) q c b →
    DualExteriorLocalImage π r c hij T e a b) →
  ∃ z : (glReal N).envelopingCenter, dualExteriorCharacter lam z = 1 ∧
    ∀ x, lift ℂ G (realInducedCenterProjection B z).val x ∈ T

theorem realDualExteriorImage (T : Submodule ℂ W) (lam : Fin N → ℂ) : RealDualExteriorImage π s hij r c T lam := by
  intro hc h
  let A := (lift ℂ G).comp (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ M))).val
  suffices ∃ z, dualExteriorCharacter lam z = 1 ∧ ∀ x ∈ (⊤ : Submodule ℂ W),
      A (realInducedCenterProjection B z) x ∈ T by
    obtain ⟨z,hz,ht⟩ := this
    exact ⟨z,hz,fun x => ht x Submodule.mem_top⟩
  apply realDiagonalCenterSeparation_image B _ A ⊤ T (fun _ _ _ => Submodule.mem_top)
  intro μ hμ
  have he := (realDiagonalCenterFiber B (Equiv.refl _) (fun _ => rfl) μ lam).mp hμ
  have huniv : Finset.univ = ({i,j} : Finset (Fin B.length)) := by ext k; simp [hc k]
  have hs (k : Fin B.length) : realDiagonalBlockSupport B μ k =
      realDiagonalShiftedSupport (realDiagonalBlockParameter B s k μ) (s k) :=
    (realDiagonalBlockCenter_eq_iff B s k (Equiv.refl _) (fun _ => rfl) _ μ).mp
      (realDiagonalBlockCenter_character B s k μ _ _)
  rw [huniv,Finset.sum_pair hij.ne,hs,hs] at he
  suffices ∃ y : L, matrixLeviDiagonalCharacter M μ y ≠ 0 ∧ ∀ x, lift ℂ G y.val x ∈ T by
    obtain ⟨y,hy,hT⟩ := this
    exact ⟨y,hy,fun x _ => hT x⟩
  refine realDualExteriorDegrees π s hij r c _ T hc ?_
  intro p q e
  exact dualExteriorLocalImage_apply π s hij r c T hc e μ
    (dualExteriorLocalImage_of_support π hij r c T e _ _ (h p q e _ _ he))

#check RealDualExteriorImage
end Langlands.NormalizedIntertwining.Archimedean
