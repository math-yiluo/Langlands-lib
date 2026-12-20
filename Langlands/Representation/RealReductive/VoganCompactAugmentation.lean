import Langlands.Representation.RealReductive.VoganCompactBoundary
import Langlands.Representation.RealReductive.VoganCompactTest

/-! # The compact relative complex in degree zero -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean HarishChandraPair ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R) (τ : VoganCompactType.{u,v,0} R)
  (n : ℕ)
open Langlands.Algebra UniversalEnvelopingAlgebra CompactEnvelopingInduction
open Langlands.Archimedean.InfinitesimalCharacter
open private intertwines_enveloping from
  Langlands.Representation.RealReductive.CompactEnvelopingInductionUniversalProof
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "S" => Q.compactIntermediatePair.kAlgebra.toSubmodule
local notation "E" => Q.compactGenerators τ n

/-- The enveloping action on an induced term. -/
def compactAction : (U) →ₐ[ℂ] Module.End ℂ (Q.compactTerm τ n).Space :=
  InducedAlgebraModule.action (LeviInduced.inclusion Q) (coefficientAction (E))

theorem compactAction_ι (X : R.complexLieAlgebra) :
    Q.compactAction τ n (ι ℂ X) = (Q.compactTerm τ n).lieAction X := rfl

/-- A generator with an enveloping algebra coefficient. -/
def compactWord (b : U) (x : Fin n → R.kAlgebra) (v : τ.module.Space) :
    (Q.compactTerm τ n).Space := Q.compactAction τ n b (Q.compactSymbol τ n x v)

theorem compactWord_tensor (b : U) (x : Fin n → R.kAlgebra) (v : τ.module.Space) :
    Q.compactWord τ n b x v = LeviInduced.tensor Q (E) b
      (exteriorPower.ιMulti ℂ n (fun i => (S).mkQ (x i)) ⊗ₜ[ℂ] v) :=
  InducedAlgebraModule.action_generator _ _ _ _

theorem compactWord_ext {V : Type z} [AddCommGroup V] [Module ℂ V]
    {f g : (Q.compactTerm τ n).Space →ₗ[ℂ] V}
    (h : ∀ b x v, f (Q.compactWord τ n b x v) = g (Q.compactWord τ n b x v)) : f = g := by
  apply InducedAlgebraModule.hom_ext
  intro b
  let t := (InducedAlgebraModule.relations (LeviInduced.inclusion Q) (coefficientAction (E))).mkQ.comp
    (TensorProduct.mk ℂ (U) (E).Space b)
  suffices f.comp t = g.comp t from LinearMap.congr_fun this
  apply TensorProduct.ext'
  intro w v
  let p := (TensorProduct.mk ℂ (⋀[ℂ]^n (R.kAlgebra ⧸ (S))) τ.module.Space).flip v
  suffices (f.comp t).comp p = (g.comp t).comp p from LinearMap.congr_fun this w
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro y
  choose x hx using fun i => (S).mkQ_surjective (y i)
  rw [← funext hx]
  have he := h b x v
  rw [Q.compactWord_tensor τ n b x v] at he
  exact he

theorem compactBoundary_action (b : U) (w : (Q.compactTerm τ (n+1)).Space) :
    (Q.compactBoundary τ n).val (Q.compactAction τ (n+1) b w) =
      Q.compactAction τ n b ((Q.compactBoundary τ n).val w) :=
  intertwines_enveloping _ _ _ (arrows.intertwines (Q.compactBoundary τ n)).2 b w

/-- The compact test restricted to the intermediate pair. -/
abbrev compactTarget := τ.projectiveModule.restrictAlong Q.zuckermanMap Q.zuckermanMap_isGeometric

/-- The degree zero map corresponds to the usual generating copy of the compact type. -/
def compactAug : (Q.compactTerm τ 0).arrows (Q.compactTarget τ) :=
  (Q.compactTermEquiv τ (Q.compactTarget τ) 0).symm
    ⟨AlternatingMap.constOfIsEmpty ℂ R.kAlgebra (Fin 0) τ.testGenerator,by
      apply (Q.mem_compactCochains_iff τ _).mpr
      exact ⟨fun _ i => Fin.elim0 i,fun k _ v => τ.testGenerator_group _ v⟩⟩

theorem compactAug_symbol (x : Fin 0 → R.kAlgebra) (v : τ.module.Space) :
    (Q.compactAug τ).val (Q.compactSymbol τ 0 x v) = τ.testGenerator v := by
  rw [compactAug,compactTermEquiv_symm_apply]
  rfl

theorem compactAug_word (b : U) (x : Fin 0 → R.kAlgebra) (v : τ.module.Space) :
    (Q.compactAug τ).val (Q.compactWord τ 0 b x v) = tensor τ.module b v := by
  have he := intertwines_enveloping (Q.compactAction τ 0) (envelopingAction τ.module)
    (Q.compactAug τ).val (arrows.intertwines (Q.compactAug τ)).2 b (Q.compactSymbol τ 0 x v)
  exact he.trans ((congrArg (envelopingAction τ.module b) (Q.compactAug_symbol τ x v)).trans
    (InducedAlgebraModule.action_generator _ _ _ _))

theorem compactAug_surjective : Function.Surjective (Q.compactAug τ).val := by
  let W := LinearMap.range (Q.compactAug τ).val
  suffices W.mkQ = 0 by
    intro y
    exact (Submodule.Quotient.mk_eq_zero W).mp (LinearMap.congr_fun this y)
  apply InducedAlgebraModule.hom_ext
  intro b v
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨_,Q.compactAug_word τ b ![] v⟩

/-- On degree one tensors the boundary is the compact Lie balancing relation. -/
theorem compactBoundary_one (b : U) (x : Fin 1 → R.kAlgebra) (v : τ.module.Space) :
    (Q.compactBoundary τ 0).val (Q.compactWord τ 1 b x v) =
      Q.compactWord τ 0 (b * ι ℂ (x 0).val) ![] v -
        Q.compactWord τ 0 b ![] (τ.module.lieAction (x 0) v) := by
  have h : (Finset.univ : Finset (Fin (0+1))) = {0} := by
    ext i
    have hi : i = 0 := by omega
    simp [hi]
  simp only [compactWord,compactBoundary_action,compactBoundary_apply,h,Finset.sum_singleton,
    Fin.val_zero, pow_zero, one_smul, Finset.univ_eq_empty, Finset.filter_empty,Finset.sum_empty,
    add_zero,map_sub,map_mul,Module.End.mul_apply,compactAction_ι]
  rw [Subsingleton.elim (Fin.removeNth (0 : Fin 1) x) (![] : Fin 0 → R.kAlgebra)]

theorem compactAug_boundary : (Q.compactAug τ).val.comp (Q.compactBoundary τ 0).val = 0 := by
  apply Q.compactWord_ext τ 1
  intro b x v
  rw [LinearMap.comp_apply,compactBoundary_one,map_sub,compactAug_word,compactAug_word,
    balance]
  exact sub_self _

set_option quotPrecheck false
local notation "W" => LinearMap.range (Q.compactBoundary τ 0).val

/-- Lift a pure tensor to degree zero modulo the boundaries. -/
private def compactAugLift : (U) ⊗[ℂ] τ.module.Space →ₗ[ℂ] ((Q.compactTerm τ 0).Space ⧸ (W)) :=
  (W).mkQ.comp ((TensorProduct.lift (Q.compactAction τ 0).toLinearMap).comp
    (TensorProduct.map LinearMap.id ((Q.compactUniversal τ 0).val ![])))

private theorem compactAugLift_apply (b : U) (v : τ.module.Space) :
    Q.compactAugLift τ (b ⊗ₜ[ℂ] v) = (W).mkQ (Q.compactWord τ 0 b ![] v) := by
  rw [compactAugLift, LinearMap.comp_apply,LinearMap.comp_apply,TensorProduct.map_tmul,
    TensorProduct.lift.tmul]
  rfl

set_option maxHeartbeats 1000000 in
private theorem compactAugLift_balance (b : U) (Z : UniversalEnvelopingAlgebra ℂ R.kAlgebra)
    (v : τ.module.Space) :
    Q.compactAugLift τ ((b * compactInclusion R Z) ⊗ₜ[ℂ] v) =
      Q.compactAugLift τ (b ⊗ₜ[ℂ] (coefficientAction τ.module Z v)) := by
  induction Z using envInduction generalizing b v with
  | algebraMap c =>
    rw [AlgHom.commutes,AlgHom.commutes,Module.algebraMap_end_apply,← Algebra.commutes c b,← Algebra.smul_def,
      TensorProduct.smul_tmul]
  | ι X =>
    rw [show compactInclusion R (ι ℂ X) = ι ℂ X.val from
        LieEnvelopingEquiv.map_generator R.kAlgebra.incl X,
      show coefficientAction τ.module (ι ℂ X) = τ.module.lieAction X from lift_ι_apply ℂ _ _,
      compactAugLift_apply,compactAugLift_apply,← sub_eq_zero,← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨_,Q.compactBoundary_one τ b ![X] v⟩
  | mul a c ha hc =>
    rw [map_mul, map_mul, ← mul_assoc, hc (b * compactInclusion R a) v,Module.End.mul_apply,ha]
  | add a c ha hc =>
    rw [map_add,map_add,LinearMap.add_apply,mul_add,TensorProduct.add_tmul,
      TensorProduct.tmul_add,map_add,map_add,ha,hc]

theorem compactExact_zero :
    LinearMap.range (Q.compactBoundary τ 0).val = LinearMap.ker (Q.compactAug τ).val := by
  apply le_antisymm (LinearMap.range_le_ker_iff.mpr (Q.compactAug_boundary τ))
  let T := InducedAlgebraModule.relations (compactInclusion R) (coefficientAction τ.module)
  have ht : T ≤ LinearMap.ker (Q.compactAugLift τ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,Z,v,rfl⟩
    change Q.compactAugLift τ _ = 0
    rw [map_sub,compactAugLift_balance,sub_self]
  let s : (Q.compactTarget τ).Space →ₗ[ℂ] ((Q.compactTerm τ 0).Space ⧸ (W)) := T.liftQ (Q.compactAugLift τ) ht
  have he : s.comp (Q.compactAug τ).val = (W).mkQ := by
    apply Q.compactWord_ext τ 0
    intro b x v
    rw [LinearMap.comp_apply,compactAug_word,Subsingleton.elim x (![] : Fin 0 → R.kAlgebra)]
    exact Q.compactAugLift_apply τ b v
  intro y hy
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (W).mkQ y = 0
  rw [← he,LinearMap.comp_apply,LinearMap.mem_ker.mp hy,map_zero]

end Langlands.RealReductive.VoganThetaParabolic
