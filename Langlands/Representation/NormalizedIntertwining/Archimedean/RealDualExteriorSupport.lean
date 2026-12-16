import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorImage

/-! # The central support of an induced tensor with a shifted dual exterior power -/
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
open private join_eq from Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorSplit
open private finite_grades from Langlands.Representation.NormalizedIntertwining.Archimedean.RealExteriorSignedGrades
open private grade_projection grade_shift diagonal_commutes from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedCenterGrades
open private shift_commutes strict_upper from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedSignedGrades

variable {N : ℕ} {B : BlockShape N} (π : Blocks ℝ B) (s : Fin B.length → ℂ)

section Annihilator
variable (F : ModuleRep.{0,0,0} (glReal N).harishChandraPair)
  (χ : (glReal N).envelopingCenter →ₐ[ℂ] ℂ) (t : ℂ)
  {W : Type} [AddCommGroup W] [Module ℂ W]
  (ρ : GLProd ℂ (blockRanks B Unit) →ₗ⁅ℂ⁆ Module.End ℂ W)
  (g : (↥(kFiniteLeviProduct π) ⊗[ℂ] F.Space) →ₗ[ℂ] W)
local notation "E" => (kFiniteLeviProduct π : Type) ⊗[ℂ] F.Space
local notation "D" => realFactorAction π F (realFirstProjector B)
local notation "L" => realTensorCoefficientDerivative π s F
local notation "A" => (D + t • LinearMap.id : Module.End ℂ (E))
local notation "H" => realGradeTail A
local notation "V" => realInducedTensorModule π s F

/-- If a projected central element annihilates the diagonal tensor, a central
annihilator with the same normalized value exists on the induced tensor.
A scalar shift of the grading is allowed. -/
theorem realInducedTensor_annihilator [FiniteDimensional ℂ F.Space]
    (hB : B.length = 2) (hg : Function.Injective g) (ha : RealInducedDiagonalAction π s F ρ g)
    (h0 : H 0 = ⊤) (hm : ∃ m : ℕ, H (m+1) = ⊥)
    (z : (glReal N).envelopingCenter) (hz : χ z = 1)
    (hk : ∀ y, lift ℂ ρ (realInducedCenterProjection B z).val y = 0) :
    ∃ w : (glReal N).envelopingCenter, χ w = 1 ∧ ∀ x, lift ℂ (V).lieAction w.val x = 0 := by
  have hstep (n : ℕ) : RealInducedCenterLowers π s F χ (H n) (H (n+1)) := by
    obtain ⟨p,hp,ht,hc⟩ := grade_projection A n
    refine realInducedCenterProjection_lower B π s F χ _ _ ρ (g.comp p) ?_ ?_ ?_ ⟨z,hz,fun _ _ => hk _⟩
    · intro y hy he
      have he' : p y = 0 := hg (he.trans (map_zero g).symm)
      simpa only [he',smul_zero,add_zero] using (hp y hy).2
    · intro i j hij y hy
      rw [LinearMap.comp_apply,ht _ (grade_shift A _ n 1 ?_ hy),map_zero]
      exact shift_commutes D _ _ _ (by intro x; rw [Nat.cast_one,one_smul,strict_upper π s F hB hij])
    · rintro ⟨⟨⟨⟩,j⟩,a,b⟩ y hy
      let u : Matrix (Fin N) (Fin N) ℝ := Matrix.single (B.index j a) (B.index j b) 1
      have he (v : E) : A (L u v) = L u (A v) := by
        simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,map_add,map_smul,u,
          diagonal_commutes π s F j a b]
      change g (p (L u y)) = _
      rw [hc _ he y hy]
      exact ha ⟨((),j),a,b⟩ _
  have hall : RealInducedCenterLowers π s F χ ⊤ ⊥ := by
    obtain ⟨m,hm⟩ := hm
    rw [← h0,← hm]
    clear hm
    induction m with
    | zero => exact hstep 0
    | succ m ih => exact ih.trans (hstep (m+1))
  obtain ⟨w,hw,hw'⟩ := hall
  refine ⟨w,hw,fun x => ?_⟩
  apply realInducedTensorEvaluation_separates π s F
  intro k
  rw [← realPair_center_compact]
  exact hw' V (LinearMap.rTensor F.Space (realInducedEvaluation π s))
    (realInducedEvaluationDerivative π s F) (fun _ => Submodule.mem_top) _
end Annihilator

variable {i j : Fin B.length} (r : ℕ) (c : ℂ) (lam : Fin N → ℂ)
local notation "F" => shiftedWedgePair N r c
local notation "V" => realInducedTensorModule π s F
local notation "D" => realFactorAction π F (realFirstProjector B)
local notation "A" => (D + ((r : ℂ) - (B.size i : ℂ) * c) • LinearMap.id : Module.End ℂ ((kFiniteLeviProduct π : Type) ⊗[ℂ] ModuleRep.Space F))
local notation "W" => (((Block.KFinite (π i) : Type) ⊗[ℂ] (Block.KFinite (π j) : Type)) ⊗[ℂ] ModuleRep.Space F)
local instance supportGroup : AddCommGroup W := tensorGroup π F i j

private theorem dualExterior_bounds (hB : B.length = 2) (hij : i < j) :
    realGradeTail A 0 = ⊤ ∧ ∃ m : ℕ, realGradeTail A (m+1) = ⊥ := by
  let d := translationBlockSplit hij
  have hw (v : Langlands.Archimedean.JacquetTranslation.Sub N r) : ∃ w : ℕ,
      ∀ x : kFiniteLeviProduct π, A (x ⊗ₜ[ℂ] dualBasis N r v) =
        (w : ℂ) • (x ⊗ₜ[ℂ] dualBasis N r v) := by
    obtain ⟨p,q,rfl,a,b,h⟩ := join_eq d (translationBlockSplit_covers hij (fun k => by omega)) v
    change d.join a b = v at h
    subst v
    refine ⟨q,fun x => ?_⟩
    rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,realFactorAction,
      LinearMap.lTensor_tmul,← d.dualInclusion_basis,dualExterior_grade hB hij,TensorProduct.tmul_smul,
      ← add_smul,Nat.cast_add,show (B.size i : ℂ) * c - p + ((p : ℂ) + q - B.size i * c) = q by ring]
  choose w hw using hw
  constructor
  · apply top_unique
    intro y hy
    clear hy
    let : AddCommGroup (↥(kFiniteLeviProduct π) ⊗[ℂ] ModuleRep.Space F) := Module.addCommMonoidToAddCommGroup ℂ
    induction y using TensorProduct.inductionOn with
    | add z t hz ht => exact Submodule.add_mem _ hz ht
    | tmul x y =>
      let b := dualBasis N r
      rw [← b.sum_repr y,TensorProduct.tmul_sum]
      apply Submodule.sum_mem
      intro v _
      rw [TensorProduct.tmul_smul]
      apply Submodule.smul_mem
      unfold realGradeTail
      apply Submodule.mem_iSup_of_mem (w v)
      rw [Module.End.mem_eigenspace_iff,Nat.cast_zero,add_zero]
      exact hw v x
  · refine (finite_grades («M» := ↥(kFiniteLeviProduct π)) (dualBasis N r) (fun v => (w v : ℤ)) A ?_).2
    intro x v
    rw [Int.cast_natCast,hw]

/-- Every character in the central support of the induced tensor comes from a
bidegree and two characters in the central supports of the block tensors. -/
def RealDualExteriorSupport (i j : Fin B.length) : Prop :=
  B.length = 2 → i < j →
  (∀ z : (glReal N).envelopingCenter, (∀ x, lift ℂ (V).lieAction z.val x = 0) →
    dualExteriorCharacter lam z = 0) →
  ∃ (p q : ℕ) (a : Fin (B.size i) → ℂ) (b : Fin (B.size j) → ℂ), p+q = r ∧
    realDiagonalShiftedSupport a (s i) + realDiagonalShiftedSupport b (s j) = (List.ofFn lam : Multiset ℂ) ∧
    DualExteriorSupport (π i) p c a ∧ DualExteriorSupport (π j) q c b

#check RealDualExteriorSupport

theorem realDualExteriorSupport : RealDualExteriorSupport π s r c lam i j := by
  intro hB hij h
  by_contra hno
  have hc : ∀ l, l = i ∨ l = j := fun l => by omega
  have ht := realDualExteriorImage π s hij r c ⊥ lam hc
    (fun p q e a b hab ha hb => False.elim (hno ⟨p,q,a,b,e,hab,ha,hb⟩))
  obtain ⟨z,hz,hk⟩ := ht
  let _ := (realShiftedWedgeModule N r c).1
  let d := realDiagonalTensorEquiv π F i j hij.ne hc
  obtain ⟨h0,hm⟩ := dualExterior_bounds π r c hB hij
  obtain ⟨w,hw,hw'⟩ := realInducedTensor_annihilator π s F (dualExteriorCharacter lam)
    (r - (B.size i : ℂ) * c) (realDiagonalTensorAction π s F i j) d.toLinearMap hB d.injective
    (realDiagonalTensorAction_spec π s F i j hij.ne hc) h0 hm z hz (fun y => hk y)
  exact one_ne_zero (hw.symm.trans (h w hw'))

end Langlands.NormalizedIntertwining.Archimedean
