import Langlands.Representation.RealReductive.VoganCompactQuotients
import Langlands.Representation.RealReductive.VoganFiniteCoefficients

/-! # Finite representatives of the fine compact labels -/

noncomputable section
namespace Langlands.RealReductive.VoganCharacterData
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (γ : VoganCharacterData R) (Q : VoganThetaParabolic R)
  (P : ParabolicPair Q.levi.group) (δ : P.zeroLeviSubgroup →* ℂˣ) (ν : P.ComplexDual)
local notation "K" => Q.levi.group.maximalCompact

/-- Pullback along left multiplication on the fine coefficient space. -/
def fineCoefficientShift (k : K) : Module.End ℂ (fineCoefficientSpace.{u,v,w} γ Q P δ ν) :=
  let T := ContinuousMap.compCLM ℂ ℂ (⟨fun y => k * y, continuous_const.mul continuous_id⟩ : C(K,K))
  T.toLinearMap.restrict (p := fineCoefficientSpace.{u,v,w} γ Q P δ ν) (by
    intro f hf
    unfold fineCoefficientSpace at hf ⊢
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨μ,hμ,x,hx,hm,l,rfl⟩ := hf
      refine Submodule.subset_span ⟨μ,hμ,x,hx,hm,l.comp (μ.module.groupAction k),?_⟩
      ext y
      change l (μ.module.groupAction (k * y) x) = l (μ.module.groupAction k (μ.module.groupAction y x))
      rw [map_mul,Module.End.mul_apply]
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
    | smul c _ _ hf => rw [map_smul]; exact Submodule.smul_mem _ c hf)

variable {γ Q P δ ν} {μ : VoganCompactType.{u,v,w} Q.levi.group}

/-- The transpose of the coefficient inclusion exhibits each fine label as a
quotient of the dual of the common coefficient space. -/
theorem IsFineCompactLabel.exists_projection (hμ : γ.IsFineCompactLabel Q P δ ν μ) :
    ∃ p : Module.Dual ℂ (fineCoefficientSpace.{u,v,w} γ Q P δ ν) →ₗ[ℂ] μ.module.Space, p ≠ 0 ∧
      ∀ (k : K) (a : Module.Dual ℂ (fineCoefficientSpace.{u,v,w} γ Q P δ ν)),
        p ((γ.fineCoefficientShift Q P δ ν k).dualMap a) = μ.module.groupAction k (p a) := by
  obtain ⟨x,hx,hm⟩ := hμ.2
  let F : Module.Dual ℂ μ.module.Space →ₗ[ℂ] (fineCoefficientSpace.{u,v,w} γ Q P δ ν) :=
    { toFun l := ⟨μ.rightCoefficient l x,Submodule.subset_span ⟨μ,hμ.1,x,hx,hm,l,rfl⟩⟩
      map_add' l q := by ext; rfl
      map_smul' c l := by ext; rfl }
  let := μ.finite
  let e := Module.evalEquiv ℂ μ.module.Space
  let p := e.symm.toLinearMap.comp F.dualMap
  have hp (a : Module.Dual ℂ (fineCoefficientSpace.{u,v,w} γ Q P δ ν)) (l : Module.Dual ℂ μ.module.Space) : l (p a) = a (F l) := by
    exact DFunLike.congr_fun (e.apply_symm_apply (F.dualMap a)) l
  refine ⟨p,?_,fun k a => ?_⟩
  · obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hx
    let a : Module.Dual ℂ (fineCoefficientSpace.{u,v,w} γ Q P δ ν) := (ContinuousMap.evalCLM ℂ (1 : K)).toLinearMap.comp
      (fineCoefficientSpace.{u,v,w} γ Q P δ ν).subtype
    intro hz
    have ha := hp a l
    rw [hz,LinearMap.zero_apply,map_zero] at ha
    change 0 = l (μ.module.groupAction 1 x) at ha
    rw [map_one,Module.End.one_apply,hl] at ha
    exact zero_ne_one ha
  · rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro l
    rw [map_sub,sub_eq_zero,hp,LinearMap.dualMap_apply]
    have ht : γ.fineCoefficientShift Q P δ ν k (F l) = F (l.comp (μ.module.groupAction k)) := by
      ext y
      change l (μ.module.groupAction (k * y) x) = l (μ.module.groupAction k (μ.module.groupAction y x))
      rw [map_mul,Module.End.mul_apply]
    rw [ht,← hp]
    rfl

/-- A finite list of fine compact labels, complete and without repetitions up to
isomorphism of compact pair modules. -/
theorem HasThetaStableData.fine_representatives (h : γ.HasThetaStableData Q P δ ν) :
    ∃ (n : ℕ) (a : Fin n → VoganCompactType.{u,v,w} Q.levi.group),
      (∀ i, γ.IsFineCompactLabel Q P δ ν (a i)) ∧
      (∀ μ : VoganCompactType.{u,v,w} Q.levi.group, γ.IsFineCompactLabel Q P δ ν μ → ∃ i, (a i).IsEquivalent μ) ∧
      ∀ i j, (a i).IsEquivalent (a j) → i = j := by
  classical
  let s := VoganCompactType.compactSetoid.{u,v,w} Q.levi.group
  let I := {c : Quotient s // ∃ μ, γ.IsFineCompactLabel Q P δ ν μ ∧ Quotient.mk s μ = c}
  choose a ha using fun i : I => i.property
  have hd (i j : I) (he : (a i).IsEquivalent (a j)) : i = j := by
    apply Subtype.ext
    rw [← (ha i).2, ← (ha j).2]
    exact Quotient.sound he
  have hi : Finite I := by
    let := h.finite_coefficientSpace.{u,v,w}
    choose p hn hp using fun i => (ha i).1.exists_projection
    exact VoganCompactType.finite_quotients (fun k => (γ.fineCoefficientShift Q P δ ν k).dualMap)
      a hd p hn hp
  let e := Finite.equivFin I
  refine ⟨_,a ∘ e.symm,fun i => (ha _).1,?_,fun i j h => e.symm.injective (hd _ _ h)⟩
  intro μ hμ
  let i : I := ⟨Quotient.mk s μ,μ,hμ,rfl⟩
  refine ⟨e i,?_⟩
  rw [Function.comp_apply,e.symm_apply_apply]
  exact Quotient.exact (ha i).2

end Langlands.RealReductive.VoganCharacterData
