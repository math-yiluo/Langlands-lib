import Langlands.Representation.RealReductive.VoganCompactIntermediate
import Langlands.Representation.RealReductive.VoganExteriorGrade
import Langlands.Representation.Archimedean.RelativeCohomologyTangent
import Langlands.Representation.Archimedean.BGChaseReps

/-! # Compact cochains for a fixed compact type -/

noncomputable section
set_option autoImplicit false
namespace Langlands
open FiniteVectors

/-- Local finiteness of the conjugation action when the source is finite-dimensional. -/
theorem FiniteVectors.isFiniteVector_linHom {K E F : Type*} [Group K] [AddCommGroup E]
    [Module ℂ E] [FiniteDimensional ℂ E] [AddCommGroup F] [Module ℂ F]
    (ρ : Representation ℂ K E) {σ : Representation ℂ K F} (hσ : ∀ y, IsFiniteVector σ y)
    (f : E →ₗ[ℂ] F) : IsFiniteVector (ρ.linHom σ) f := by
  let b := Module.finBasis ℂ E
  let S := ⨆ i, orbitSpan σ (f (b i))
  have : ∀ i, FiniteDimensional ℂ (orbitSpan σ (f (b i))) := fun i => hσ _
  have : FiniteDimensional ℂ S := by unfold S; infer_instance
  let p : (E →ₗ[ℂ] S) →ₗ[ℂ] (E →ₗ[ℂ] F) := LinearMap.compRight ℂ S.subtype
  have hle : orbitSpan (ρ.linHom σ) f ≤ LinearMap.range p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    refine ⟨(ρ.linHom σ k f).codRestrict S ?_,rfl⟩
    intro x
    change σ k (f (ρ k⁻¹ x)) ∈ S
    rw [← b.sum_repr (ρ k⁻¹ x)]
    simp only [map_sum,map_smul]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem i (action_mem_orbitSpan σ k (f (b i))))
  exact Submodule.finiteDimensional_of_le hle

namespace RealReductive.VoganThetaParabolic
open Langlands.Archimedean HarishChandraPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w t
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R) (τ : VoganCompactType.{u,v,w} R)
  (C : ModuleRep.{v,u,t} Q.intermediatePair)
local notation "j" => Q.levi.compactInclusion
local notation "D" => Q.compactIntermediatePair
local notation "H" => τ.module.Space →ₗ[ℂ] C.Space

/-- Conjugation by the compact Levi on the coefficient Hom space. -/
abbrev compactHomGroup : Representation ℂ Q.levi.group.maximalCompact (H) :=
  Representation.linHom (τ.module.groupAction.comp (j)) C.groupAction

/-- The compact Lie algebra action on the same space. -/
abbrev compactHomLie : R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (H) :=
  BGChase.homLie τ.module.lieAction (C.lieAction.comp R.kAlgebra.incl)

set_option maxHeartbeats 800000 in
theorem compactHom_deriv (c : ℝ → Q.levi.group.maximalCompact) (X : R.kAlgebra)
    (hc : (D).IsTangent c X) (f : H) (l : Module.Dual ℂ (H)) :
    HasDerivAt (fun t => l (Q.compactHomGroup τ C (c t) f))
      (l (Q.compactHomLie τ C X f)) 0 := by
  have := τ.finite
  let ρ : Representation ℂ Q.levi.group.maximalCompact τ.module.Space := τ.module.groupAction.comp (j)
  have hd (x) (p : τ.module.Space →ₗ[ℂ] ℂ) :
      HasDerivAt (fun t => p (ρ (c t)⁻¹ x)) (p ((-τ.module.lieAction X) x)) 0 := by
    have ht := τ.module.isGKModule.2.2.1 (fun t => (j (c t))⁻¹) (-X)
      (R.isPairTangent_inv (Q.compactIntermediate_tangent hc)) x p
    simpa only [ρ,MonoidHom.comp_apply,map_inv,map_neg] using ht
  have he : homDifferential (-τ.module.lieAction X) (C.lieAction X.val) f = Q.compactHomLie τ C X f := by
    ext x
    change C.lieAction X.val (f x) + f ((-τ.module.lieAction X) x) =
      C.lieAction X.val (f x) - f (τ.module.lieAction X x)
    rw [LinearMap.neg_apply,map_neg,sub_eq_add_neg]
  rw [← he]
  exact hasDerivAt_linHom (ρ := ρ) (σ := C.groupAction)
    (Q.compactIntermediate_compatible.tangent_zero c X hc) (fun _ => by unfold IsFiniteVector; infer_instance)
    hd (C.isGKModule.2.2.1 c X.val (Q.compactIntermediate_tangent hc))
    (isFiniteVector_linHom ρ C.isGKModule.1 f) l

/-- Relative cochains for the compact algebra and compact Levi group, with
coefficients in the maps from a fixed compact type. -/
abbrev compactCochains (n : ℕ) : Submodule ℂ (R.kAlgebra [⋀^Fin n]→ₗ[ℂ] (H)) :=
  (D).cochains (Q.compactHomGroup τ C) (Q.compactHomLie τ C) n

variable {n : ℕ}

theorem mem_compactCochains_iff {F : R.kAlgebra [⋀^Fin n]→ₗ[ℂ] (H)} :
    F ∈ Q.compactCochains τ C n ↔
      (∀ x i, x i ∈ LinearMap.range Q.compactLieInclusion.toLinearMap → F x = 0) ∧
      (∀ k x v, F (fun i => R.compactPair.ad (j k) (x i)) (τ.module.groupAction (j k) v) =
        C.groupAction k (F x v)) := by
  constructor
  · intro hf
    refine ⟨hf.1.1,fun k x v => ?_⟩
    change F (fun i => (D).ad k (x i)) _ = _
    rw [hf.2 k x]
    simp only [compactHomGroup,Representation.linHom_apply,LinearMap.comp_apply,MonoidHom.comp_apply,
      map_inv,← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
  · rintro ⟨ha,hb⟩
    have he : F ∈ (D).equivariantCochains (Q.compactHomGroup τ C) n := by
      intro k x
      ext v
      have ht := hb k x (τ.module.groupAction (j k⁻¹) v)
      rw [← Module.End.mul_apply,← map_mul,← map_mul,mul_inv_cancel,map_one,map_one,
        Module.End.one_apply] at ht
      exact ht
    exact ⟨⟨ha,fun _ hy => (D).equivariantCochain_apply_lie Q.compactIntermediate_compatible
      (Q.compactHom_deriv τ C) he hy⟩,he⟩

variable {Q} {γ : VoganCharacterData R} {τ₀ : VoganCompactType.{u,v,0} R}
  {V : ModuleRep.{v,u,t} Q.parabolicPair}

theorem HasRootGeometry.gradedCochain (h : Q.HasRootGeometry γ.cartan γ.weight)
    {F : R.kAlgebra [⋀^Fin n]→ₗ[ℂ] (τ₀.module.Space →ₗ[ℂ] Coinduced.space Q V)}
    (hf : F ∈ Q.compactCochains τ₀ (Coinduced.moduleRep Q V) n) :
    IsGradedCochain γ τ₀ V F := by
  refine ⟨hf.1.1,fun x v => ?_⟩
  have he := LinearMap.congr_fun (hf.1.2 γ.compactGradingPoint (h.compactLift (lie_self _)) x) v
  rw [LinearMap.sum_apply] at he
  exact (sub_eq_iff_eq_add'.mp he)

end RealReductive.VoganThetaParabolic
end Langlands
