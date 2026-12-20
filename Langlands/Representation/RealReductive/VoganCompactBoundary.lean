import Langlands.Representation.RealReductive.VoganCompactTerm
import Langlands.Representation.Archimedean.ChevalleyEilenbergSquare

/-! # The boundary on the compact relative terms -/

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
  (C : ModuleRep.{v,u,z} Q.intermediatePair) (n : ℕ)
local notation "D" => Q.compactIntermediatePair
local notation "inc" => Q.levi.compactInclusion

theorem compactHom_cov (k : Q.levi.group.maximalCompact) (X : R.kAlgebra)
    (f : τ.module.Space →ₗ[ℂ] C.Space) :
    Q.compactHomGroup τ C k (Q.compactHomLie τ C X f) =
      Q.compactHomLie τ C ((D).ad k X) (Q.compactHomGroup τ C k f) := by
  ext a
  have ha : τ.module.groupAction (inc k)⁻¹ (τ.module.lieAction (R.compactPair.ad (inc k) X) a) =
      τ.module.lieAction X (τ.module.groupAction (inc k)⁻¹ a) := by
    rw [τ.module.isGKModule.2.2.2, ← Module.End.mul_apply (R.compactPair.ad _), ← map_mul, inv_mul_cancel,
      map_one, Module.End.one_apply]
  simp only [compactHomGroup,compactHomLie,Representation.linHom_apply,LinearMap.comp_apply,
    MonoidHom.comp_apply,map_inv,BGChase.homLie_apply,LieHom.comp_apply,map_sub]
  rw [C.isGKModule.2.2.2]
  change _ - _ = _ - C.groupAction k (f (τ.module.groupAction (inc k)⁻¹
    (τ.module.lieAction (R.compactPair.ad (inc k) X) a)))
  rw [ha]
  rfl

/-- The compact relative cochain differential for Hom coefficients. -/
def compactCoboundary : Q.compactCochains τ C n →ₗ[ℂ] Q.compactCochains τ C (n+1) :=
  ((chevalleyEilenbergD (Q.compactHomLie τ C) n).comp (Q.compactCochains τ C n).subtype).codRestrict _
    (fun f => by
      refine ⟨chevalleyEilenbergD_mem_relativeCochains _ _ f.property.1, ?_⟩
      intro k x
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, chevalleyEilenbergD_apply]
      exact (D).differential_apply_ad (Q.compactHom_cov τ C) f.property.2 k x)

theorem compactCoboundary_square (f : Q.compactCochains τ C n) :
    Q.compactCoboundary τ C (n+1) (Q.compactCoboundary τ C n f) = 0 :=
  Subtype.ext (chevalleyEilenbergD_square (Q.compactHomLie τ C) n f.val)

theorem compactCoboundary_apply (f : Q.compactCochains τ C n)
    (x : Fin (n+1) → R.kAlgebra) (a : τ.module.Space) :
    (Q.compactCoboundary τ C n f).val x a =
      (∑ j : Fin (n+1), ((-1 : ℤ) ^ (j : ℕ)) •
        (C.lieAction (x j).val (f.val (Fin.removeNth j x) a) -
          f.val (Fin.removeNth j x) (τ.module.lieAction (x j) a))) +
      ∑ j : Fin (n+1), ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j),
        ((-1 : ℤ) ^ (j : ℕ)) • f.val (Function.update (Fin.removeNth j x) i ⁅x i.castSucc, x j⁆) a := by
  change chevalleyEilenbergD (Q.compactHomLie τ C) n f.val x a = _
  rw [chevalleyEilenbergD_apply,chevalleyEilenbergDifferential_apply]
  simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply]
  rfl

/-- The cochain represented by the identity of an induced term. -/
def compactUniversal : Q.compactCochains τ (Q.compactTerm τ n) n :=
  Q.compactTermEquiv τ (Q.compactTerm τ n) n ⟨LinearMap.id,fun _ _ => rfl,fun _ _ => rfl⟩

/-- Transpose the cochain differential by evaluating it on the universal cochain. -/
def compactBoundary : (Q.compactTerm τ (n+1)).arrows (Q.compactTerm τ n) :=
  (Q.compactTermEquiv τ (Q.compactTerm τ n) (n+1)).symm
    (Q.compactCoboundary τ (Q.compactTerm τ n) n (Q.compactUniversal τ n))

theorem compactBoundary_apply (x : Fin (n+1) → R.kAlgebra) (a : τ.module.Space) :
    (Q.compactBoundary τ n).val (Q.compactSymbol τ (n+1) x a) =
      (∑ j : Fin (n+1), ((-1 : ℤ) ^ (j : ℕ)) •
        ((Q.compactTerm τ n).lieAction (x j).val (Q.compactSymbol τ n (Fin.removeNth j x) a) -
          Q.compactSymbol τ n (Fin.removeNth j x) (τ.module.lieAction (x j) a))) +
      ∑ j : Fin (n+1), ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j),
        ((-1 : ℤ) ^ (j : ℕ)) • Q.compactSymbol τ n
          (Function.update (Fin.removeNth j x) i ⁅x i.castSucc, x j⁆) a := by
  rw [compactBoundary,compactTermEquiv_symm_apply,compactCoboundary_apply]
  rfl

theorem compactTermEquiv_boundary (f : (Q.compactTerm τ n).arrows C) :
    Q.compactTermEquiv τ C (n+1) ((arrows.intertwines (Q.compactBoundary τ n)).pre C f) =
      Q.compactCoboundary τ C n (Q.compactTermEquiv τ C n f) := by
  apply Subtype.ext
  ext x a
  rw [compactTermEquiv_apply,compactCoboundary_apply]
  change f.val ((Q.compactBoundary τ n).val _) = _
  simp only [compactBoundary_apply, map_add,map_sum,map_zsmul,map_sub,
    (arrows.intertwines f).2,compactTermEquiv_apply]
  rfl

set_option maxHeartbeats 800000 in
theorem compactBoundary_square :
    (Q.compactBoundary τ n).val.comp (Q.compactBoundary τ (n+1)).val = 0 := by
  have h : (arrows.intertwines (Q.compactBoundary τ (n+1))).pre _ (Q.compactBoundary τ n) = 0 := by
    apply (Q.compactTermEquiv τ (Q.compactTerm τ n) (n+2)).map_eq_zero_iff.mp
    rw [compactTermEquiv_boundary]
    unfold compactBoundary
    rw [LinearEquiv.apply_symm_apply,compactCoboundary_square]
  exact congrArg Subtype.val h

end Langlands.RealReductive.VoganThetaParabolic
