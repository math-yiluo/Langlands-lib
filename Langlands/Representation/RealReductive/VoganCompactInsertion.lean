import Langlands.Representation.RealReductive.VoganCompactJet
import Mathlib.LinearAlgebra.Alternating.Curry

/-! # Insertion in the compact relative terms -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean HarishChandraPair Langlands.Algebra UniversalEnvelopingAlgebra
open CompactEnvelopingInduction (coefficientAction)
open private intertwines_enveloping from
  Langlands.Representation.RealReductive.CompactEnvelopingInductionUniversalProof
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v z w

section
variable {M : Type*} [AddCommGroup M] [Module ℂ M] (n : ℕ)

/-- Left multiplication by a vector in the exterior algebra. -/
def wedgeFront : M →ₗ[ℂ] (⋀[ℂ]^n M) →ₗ[ℂ] (⋀[ℂ]^(n+1) M) :=
  exteriorPower.alternatingMapLinearEquiv.toLinearMap.comp
    (exteriorPower.ιMulti ℂ (n+1) (M := M)).curryLeft

theorem wedgeFront_apply (z : M) (x : Fin n → M) :
    wedgeFront n z (exteriorPower.ιMulti ℂ n x) = exteriorPower.ιMulti ℂ (n+1) (Fin.cons z x) := by
  rw [wedgeFront,LinearMap.comp_apply,LinearEquiv.coe_coe,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem wedgeFront_deriv (A : Module.End ℂ M) (z : M) (w : ⋀[ℂ]^n M) :
    exteriorPowerDerivation (n+1) A (wedgeFront n z w) =
      wedgeFront n (A z) w + wedgeFront n z (exteriorPowerDerivation n A w) := by
  suffices (exteriorPowerDerivation (n+1) A).comp (wedgeFront n z) =
      wedgeFront n (A z) + (wedgeFront n z).comp (exteriorPowerDerivation n A) from
    LinearMap.congr_fun this w
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro x
  simp only [LinearMap.compAlternatingMap_apply,LinearMap.comp_apply,LinearMap.add_apply,
    wedgeFront_apply,exteriorPowerDerivation_apply_ιMulti,map_sum]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.update_cons_zero,Fin.cons_update]

end

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra

namespace LeviInduced

variable (E : ModuleRep.{v,u,w} Q.levi.group.compactPair)
  {V : Type z} [AddCommGroup V] [Module ℂ V]
  (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)

theorem generator_lie (Z : Q.levi.group.kAlgebra) (x : E.Space) :
    (moduleRep Q E).lieAction (Q.compactLeviMap Z) (generator Q E x) =
      generator Q E (E.lieAction Z x) := by
  change lieAction Q E _ (tensor Q E 1 x) = tensor Q E 1 _
  rw [lie_tensor,mul_one,← balance,one_mul]

/-- The Lie algebra universal property, with no group action required on the target. -/
theorem extend_lie (t : E.Space →ₗ[ℂ] V)
    (ht : ∀ Z x, t (E.lieAction Z x) = π (Q.compactLeviMap Z) (t x)) :
    ∃ f : (moduleRep Q E).Space →ₗ[ℂ] V,
      (∀ X u, f ((moduleRep Q E).lieAction X u) = π X (f u)) ∧
      ∀ x, f (generator Q E x) = t x := by
  let d := lift ℂ π
  have hgen (Z : Q.levi.group.kAlgebra) (x : E.Space) :
      t (coefficientAction E (ι ℂ Z) x) = (d.comp (inclusion Q)) (ι ℂ Z) (t x) := by
    rw [coefficientAction,lift_ι_apply,AlgHom.comp_apply,inclusion,LieEnvelopingEquiv.map_generator]
    exact (ht Z x).trans (congrArg (fun l : Module.End ℂ V => l (t x)) (lift_ι_apply ℂ π _).symm)
  have hb (b : UniversalEnvelopingAlgebra ℂ Q.levi.group.kAlgebra) (x : E.Space) :
      t (coefficientAction E b x) = d (inclusion Q b) (t x) :=
    intertwines_enveloping _ (d.comp (inclusion Q)) t hgen b x
  let T := TensorProduct.lift d.toLinearMap ∘ₗ TensorProduct.map LinearMap.id t
  have ht' (a : U) (x : E.Space) : T (a ⊗ₜ[ℂ] x) = d a (t x) := by simp [T]
  let S := InducedAlgebraModule.relations (inclusion Q) (coefficientAction E)
  have hk : S ≤ LinearMap.ker T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,b,x,rfl⟩
    change T _ = 0
    rw [map_sub,ht',ht',map_mul,Module.End.mul_apply,← hb,sub_self]
  let f := S.liftQ T hk
  have hf (a : U) (x : E.Space) : f (tensor Q E a x) = d a (t x) := ht' a x
  refine ⟨f,?_,?_⟩
  · intro X
    have h : f.comp (lieAction Q E X) = (π X).comp f := by
      apply InducedAlgebraModule.hom_ext
      intro a x
      change f (lieAction Q E X (tensor Q E a x)) = π X (f (tensor Q E a x))
      rw [lie_tensor,hf,hf,map_mul,Module.End.mul_apply]
      rw [show d (ι ℂ X) = π X from lift_ι_apply ℂ π X]
    exact LinearMap.congr_fun h
  · intro x
    change f (tensor Q E 1 x) = t x
    rw [hf,map_one,Module.End.one_apply]

end LeviInduced

namespace CompactJet
variable {Q} (J : Q.CompactJet) (τ : VoganCompactType.{u,v,0} R) (n : ℕ)
local notation "S" => Q.compactIntermediatePair.kAlgebra.toSubmodule
local notation "T" => R.kAlgebra ⧸ Q.compactIntermediatePair.kAlgebra.toSubmodule
local notation "E" => Q.compactGenerators τ
local notation "P" => Q.compactTerm τ
local notation "gen" => LeviInduced.generator Q

private theorem tensor_commutator {L X Y V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ X) (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ Y)
    (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (Z : L) (f g : X →ₗ[ℂ] Y)
    (h : ∀ w, ρ Z (f w) = g w + f (π Z w)) (x : X ⊗[ℂ] V) :
    tensorLieAction ρ σ Z (f.rTensor V x) =
      g.rTensor V x + f.rTensor V (tensorLieAction π σ Z x) := by
  suffices (tensorLieAction ρ σ Z).comp (f.rTensor V) =
      g.rTensor V + (f.rTensor V).comp (tensorLieAction π σ Z) from LinearMap.congr_fun this x
  apply TensorProduct.ext'
  intro y v
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.rTensor_tmul,
    tensorLieAction_tmul,h,map_add,TensorProduct.add_tmul,add_assoc]

private def front : (T) →ₗ[ℂ] (Q.compactWedge n).Space →ₗ[ℂ] (Q.compactWedge (n+1)).Space :=
  wedgeFront n

/-- Insert the tangent vector determined by an enveloping algebra element into a generator. -/
def insertGenerator : (U) →ₗ[ℂ] (E n).Space →ₗ[ℂ] (E (n+1)).Space :=
  (LinearMap.rTensorHom (Q.restrictedType τ).Space).comp ((front (Q := Q) n).comp J.fieldMap)

set_option maxHeartbeats 1000000 in
theorem insertGenerator_lie (Z : Q.levi.group.kAlgebra) (a : U) (x : (E n).Space) :
    (E (n+1)).lieAction Z (J.insertGenerator τ n a x) =
      J.insertGenerator τ n (ι ℂ (Q.compactLeviMap Z) * a) x +
        J.insertGenerator τ n a ((E n).lieAction Z x) := by
  refine tensor_commutator (Q.compactWedge n).lieAction (Q.compactWedge (n+1)).lieAction
    (Q.restrictedType τ).lieAction Z (front (Q := Q) n (J.fieldMap a))
    (front (Q := Q) n (J.fieldMap (ι ℂ (Q.compactLeviMap Z) * a))) ?_ x
  intro w
  rw [J.cov Z]
  exact wedgeFront_deriv n (Q.compactTangentLie Z) (J.fieldMap a) w

private def regular : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (U) :=
  (Algebra.lmul ℂ (U)).toLieHom.comp (ι ℂ)

set_option maxHeartbeats 1000000 in
private theorem exists_insertion :
    ∃ f : (P n).Space →ₗ[ℂ] (U) →ₗ[ℂ] (P (n+1)).Space,
      (∀ X u a, f ((P n).lieAction X u) a =
        (P (n+1)).lieAction X (f u a) - f u (ι ℂ X * a)) ∧
      ∀ x a, f (gen (E n) x) a = gen (E (n+1)) (J.insertGenerator τ n a x) := by
  let π := BGChase.homLie (regular (R := R)) (P (n+1)).lieAction
  let t := ((LinearMap.compRight ℂ (gen (E (n+1)))).comp (J.insertGenerator τ n).flip)
  have ht (Z) (x) : t ((E n).lieAction Z x) = π (Q.compactLeviMap Z) (t x) := by
    ext a
    change gen (E (n+1)) (J.insertGenerator τ n a ((E n).lieAction Z x)) =
      (P (n+1)).lieAction (Q.compactLeviMap Z) (gen (E (n+1)) (J.insertGenerator τ n a x)) -
        gen (E (n+1)) (J.insertGenerator τ n (ι ℂ (Q.compactLeviMap Z) * a) x)
    rw [LeviInduced.generator_lie,insertGenerator_lie,map_add,add_sub_cancel_left]
  obtain ⟨f,hf,hg⟩ := LeviInduced.extend_lie Q (E n) π t ht
  exact ⟨f,fun X u a => LinearMap.congr_fun (hf X u) a,fun x a => LinearMap.congr_fun (hg x) a⟩

/-- The family of insertion maps, obtained from the Lie module map into the Hom space. -/
def insertion : (U) →ₗ[ℂ] (P n).Space →ₗ[ℂ] (P (n+1)).Space :=
  (J.exists_insertion τ n).choose.flip

theorem insertion_lie (a : U) (X : R.complexLieAlgebra) (w : (P n).Space) :
    J.insertion τ n a ((P n).lieAction X w) =
      (P (n+1)).lieAction X (J.insertion τ n a w) - J.insertion τ n (ι ℂ X * a) w :=
  (J.exists_insertion τ n).choose_spec.1 X w a

theorem insertion_generator (a : U) (w : (E n).Space) :
    J.insertion τ n a (gen (E n) w) = gen (E (n+1)) (J.insertGenerator τ n a w) :=
  (J.exists_insertion τ n).choose_spec.2 w a

set_option maxHeartbeats 800000 in
theorem insertion_symbol (a : U) {Y : R.kAlgebra} (ha : J.fieldMap a = (S).mkQ Y)
    (x : Fin n → R.kAlgebra) (v : τ.module.Space) :
    J.insertion τ n a (Q.compactSymbol τ n x v) = Q.compactSymbol τ (n+1) (Fin.cons Y x) v := by
  rw [compactSymbol,insertion_generator,compactSymbol]
  apply congrArg (gen (E (n+1)))
  apply congrArg (fun w : ⋀[ℂ]^(n+1) (T) => w ⊗ₜ[ℂ] v)
  change wedgeFront n (J.fieldMap a) (exteriorPower.ιMulti ℂ n (fun i => (S).mkQ (x i))) = _
  rw [ha,wedgeFront_apply]
  have he : (Fin.cons ((S).mkQ Y) (fun i => (S).mkQ (x i)) : Fin (n+1) → (T)) =
      fun i => (S).mkQ ((Fin.cons Y x : Fin (n+1) → R.kAlgebra) i) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [he]

theorem insertion_one_symbol (x : Fin n → R.kAlgebra) (v : τ.module.Space) :
    J.insertion τ n 1 (Q.compactSymbol τ n x v) = 0 := by
  rw [compactSymbol,insertion_generator]
  have he : J.insertGenerator τ n 1 = 0 := by
    change LinearMap.rTensorHom (Q.restrictedType τ).Space (front (Q := Q) n (J.fieldMap 1)) = 0
    rw [J.at_one,map_zero,map_zero]
  rw [he,LinearMap.zero_apply,map_zero]

theorem insertion_one_lie_symbol (X : R.complexLieAlgebra)
    (x : Fin n → R.kAlgebra) (v : τ.module.Space) :
    J.insertion τ n 1 ((P n).lieAction X (Q.compactSymbol τ n x v)) =
      Q.compactSymbol τ (n+1) (Fin.cons (J.proj X) x) v := by
  rw [insertion_lie,insertion_one_symbol,map_zero,zero_sub,mul_one]
  have h : J.fieldMap (-ι ℂ X) = (S).mkQ (J.proj X) := by rw [map_neg,J.first,neg_neg]
  rw [← J.insertion_symbol τ n _ h,map_neg,LinearMap.neg_apply]

end CompactJet
end Langlands.RealReductive.VoganThetaParabolic
