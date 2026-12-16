import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorWeights
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDecreasingSegmentHead
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedCompactBound
import Langlands.Representation.RealReductive.Vogan.CoinductionTensor

/-! # Exterior weights on a simple head from a functional upstairs -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.HighestStep
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair Langlands.RealReductive
open Langlands.GeneralLinear Langlands.Automorphic.ComplexPlaceParameter UniversalEnvelopingAlgebra
open scoped TensorProduct
open Module (Dual)
attribute [local instance 100] LieRing.ofAssociativeRing
open private tensorEvaluation_rTensor from Langlands.Representation.RealReductive.Vogan.CoinductionTensor

variable {n : ℕ} {X L : ModuleRep.{0,0,0} (glReal n).harishChandraPair}

private theorem head_range {q : X.Space →ₗ[ℂ] L.Space}
    (hq : RealSegmentHeadMap (Y := X) (L := L) q)
    {D : ModuleRep.{0,0,0} (glReal n).harishChandraPair}
    {a : D.Space →ₗ[ℂ] X.Space} (ha : D.Intertwines X a)
    (h : ∃ u, q (a u) ≠ 0) : Function.Surjective a := by
  apply LinearMap.range_eq_top.mp
  by_contra ht
  have hle : LinearMap.range a ≤ LinearMap.ker q := hq.2.2 _
    (by rintro k _ ⟨v,rfl⟩; exact ⟨_,ha.1 k v⟩)
    (by rintro A _ ⟨v,rfl⟩; exact ⟨_,ha.2 A v⟩) ht
  obtain ⟨v,hv⟩ := h
  exact hv (hle ⟨v,rfl⟩)

/-- Every central operator acting nontrivially on the head tensor has a
surjective adjoint into the original module. -/
theorem head_tensorAdjunction_surjective {q : X.Space →ₗ[ℂ] L.Space}
    (hq : RealSegmentHeadMap (Y := X) (L := L) q)
    (F : ModuleRep.{0,0,0} (glReal n).harishChandraPair) [FiniteDimensional ℂ F.Space]
    (z : (glReal n).envelopingCenter)
    (hn : ∃ x, lift ℂ (L.tensorProduct F (fun _ _ h => (show (glReal n).IsPairTangent _ _ from h).1)).lieAction
      z.val x ≠ 0) :
    let Y := X.tensorProduct F (fun _ _ h => (show (glReal n).IsPairTangent _ _ from h).1)
    Function.Surjective (ModuleRep.tensorAdjunction Y X F (lift ℂ Y.lieAction z.val)) := by
  intro Y
  let Z := L.tensorProduct F (fun _ _ h => (show (glReal n).IsPairTangent _ _ from h).1)
  let T := lift ℂ Y.lieAction z.val
  have ht : Y.Intertwines Y T :=
    ⟨fun k x => realPair_center_compact Y z k x,fun A x => lift_center_commutes_lie Y.lieAction z A x⟩
  have ha := (ModuleRep.pairModuleTensorAdjunction _ _ _ Y X F
    (fun _ _ h => (show (glReal n).IsPairTangent _ _ from h).1)
    (fun _ _ h => (glReal n).isPairTangent_inv h) T).mp ht
  apply head_range hq ha
  have hq' : Y.Intertwines Z (q.rTensor F.Space) := ModuleRep.tensorProduct_intertwines hq.1
  obtain ⟨x,hx⟩ := hn
  obtain ⟨w,rfl⟩ := LinearMap.rTensor_surjective F.Space hq.2.1 x
  by_contra! he
  apply hx
  rw [← lift_apply_map_of_intertwines _ _ _ (fun A v => hq'.2 A v)]
  apply (tensorDualEvaluationEquiv L.Space F.Space).injective
  rw [map_zero]
  apply LinearMap.ext
  intro ℓ
  rw [tensorEvaluation_rTensor,LinearMap.zero_apply]
  have he' := he (w ⊗ₜ[ℂ] ℓ)
  rw [ModuleRep.tensorAdjunction_tmul] at he'
  exact he'

theorem dualExterior_detect {J : Block ℝ n} {q : X.Space →ₗ[ℂ] (realBlockPairModule J).Space}
    (hq : RealSegmentHeadMap (Y := X) (L := realBlockPairModule J) q)
    {p : Dual ℂ X.Space} (hp : p ≠ 0) {r : ℕ} {c : ℂ} {a : Fin n → ℂ}
    (hs : DualExteriorSupport J r c a) (z : (glReal n).envelopingCenter)
    (hz : dualExteriorCharacter a z = 1) :
    ∃ w v, wedgeSlice X r p v (lift ℂ (wedgeTensor X r c).lieAction z.val w) ≠ 0 := by
  let F := shiftedWedgePair n r c
  let Y := wedgeTensor X r c
  let T := lift ℂ Y.lieAction z.val
  let A := ModuleRep.tensorAdjunction Y X F T
  have ha : Function.Surjective A := head_tensorAdjunction_surjective hq F z (by
    by_contra! h
    exact zero_ne_one ((hs z h).symm.trans hz))
  by_contra! hn
  apply hp
  apply LinearMap.ext
  intro x
  obtain ⟨u,rfl⟩ := ha x
  rw [LinearMap.zero_apply]
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | tmul w ℓ =>
    obtain ⟨v,rfl⟩ := (Module.evalEquiv ℂ (Wedge n r)).surjective ℓ
    have h (t : X.Space ⊗[ℂ] Dual ℂ (Wedge n r)) :
        p (tensorDualEvaluationEquiv X.Space (Dual ℂ (Wedge n r)) t
          (Module.evalEquiv ℂ (Wedge n r) v)) = wedgeSlice X r p v t := by
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
      | tmul x y =>
        rw [tensorDualEvaluationEquiv_tmul,map_smul,wedgeSlice_tmul,smul_eq_mul,mul_comm]
        rfl
    rw [show A = ModuleRep.tensorAdjunction Y X F T from rfl,ModuleRep.tensorAdjunction_tmul]
    exact (h (T w)).trans (hn w v)

/-- Any nonzero normalized functional on a presentation with simple head
bounds the central support of the translated head. -/
def RealDualExteriorHead : Prop :=
  ∀ {n : ℕ} (X : ModuleRep.{0,0,0} (glReal n).harishChandraPair) (J : Block ℝ n)
    (q : X.Space →ₗ[ℂ] (realBlockPairModule J).Space) (p : Dual ℂ X.Space) (lam : Fin n → ℂ),
    RealSegmentHeadMap (Y := X) (L := realBlockPairModule J) q → p ≠ 0 →
    (∀ a x, p (realUnits X.lieAction a a x) = (lam a + rho n a) * p x) →
    (∀ a b, a < b → ∀ x, p (realUnits X.lieAction a b x) = 0) →
    ∀ (r : ℕ) (c : ℂ) (a : Fin n → ℂ), DualExteriorSupport J r c a →
    ∃ f : Fin r → Fin n, Function.Injective f ∧
      (List.ofFn a : Multiset ℂ) = List.ofFn (exteriorShift lam c f) ∧
      ∀ i j, j < i → (∀ x, p (realUnits X.lieAction i j x) = 0) → (∃ k, f k = i) → ∃ k, f k = j

#check RealDualExteriorHead

theorem realDualExteriorHead : RealDualExteriorHead := by
  intro n X J q p lam hq hp hd hu r c a ha
  obtain ⟨f,hf,hχ,h⟩ := realDualExteriorWeights X r c p lam (dualExteriorCharacter a) hd hu
    (dualExterior_detect hq hp ha)
  exact ⟨f,hf,Multiset.coe_eq_coe.mpr
    ((realPairedNormalizedCharacter_eq_iff (Equiv.refl _) (fun _ => rfl) a _).mp hχ),h⟩

end Langlands.NormalizedIntertwining.Archimedean.HighestStep
