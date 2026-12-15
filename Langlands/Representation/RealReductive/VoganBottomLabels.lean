import Langlands.Representation.RealReductive.VoganCompactBottom
import Langlands.Representation.RealReductive.VoganCompactOccurrence
import Langlands.Representation.RealReductive.VoganCommonCompactCartan
import Langlands.Representation.RealReductive.VoganFineRepresentatives

/-! # Recovering the labels of a refined decomposition from compact bottom maps -/

noncomputable section
namespace Langlands.RealReductive
open Langlands.Archimedean.HarishChandraPair Module
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w w' i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {ι : Type i} [Fintype ι] {X : ModuleRep.{v,u,w} R.harishChandraPair}
  {Y : ι → ModuleRep.{v,u,w'} R.harishChandraPair}
  {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,0} Q.levi.group} {τ σ : VoganCompactType.{u,v,0} R}

theorem IsPairModuleDirectSum.compact_retract (h : IsPairModuleDirectSum X Y) (a : ι) :
    ∃ (i : (Y a).groupAction.IntertwiningMap X.groupAction)
      (p : X.groupAction.IntertwiningMap (Y a).groupAction), Function.LeftInverse p i := by
  classical
  let j := h.choose
  have hj := h.choose_spec.1
  let e : (∀ a, (Y a).Space) ≃ₗ[ℂ] X.Space := LinearEquiv.ofBijective
    { toFun := fun x => ∑ a, j a (x a)
      map_add' := by intros; simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
    h.choose_spec.2
  have he (g : R.maximalCompact) (x : ∀ a, (Y a).Space) :
      e (fun a => (Y a).groupAction g (x a)) = X.groupAction g (e x) := by
    change ∑ a, j a ((Y a).groupAction g (x a)) = X.groupAction g (∑ a, j a (x a))
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => (hj a).1 g (x a)
  have he' (g : R.maximalCompact) (x : X.Space) :
      e.symm (X.groupAction g x) = fun a => (Y a).groupAction g (e.symm x a) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  refine ⟨(j a).intertwiningMap_of_isIntertwiningMap _ _ (hj a).1,
    ((LinearMap.proj a).comp e.symm.toLinearMap).intertwiningMap_of_isIntertwiningMap _ _
      (fun k x => congrFun (he' k x) a),?_⟩
  intro x
  change e.symm (j a x) a = x
  have hx : e (Pi.single a x) = j a x := by
    change ∑ b, j b ((Pi.single a x : ∀ b, (Y b).Space) b) = j a x
    rw [Finset.sum_eq_single a,Pi.single_eq_same]
    · exact fun b _ hba => by rw [Pi.single_eq_of_ne hba,map_zero]
    · simp
  rw [← hx,e.symm_apply_apply,Pi.single_eq_same]

namespace VoganThetaParabolic

/-- A compact type contains the twisted Levi type in its compact nilradical invariants. -/
def HasCompactBottom (Q : VoganThetaParabolic R) (μ : VoganCompactType.{u,v,0} Q.levi.group)
    (τ : VoganCompactType.{u,v,0} R) : Prop :=
  ∃ f : μ.module.Space →ₗ[ℂ] τ.module.Space, Q.IsTwistedIntertwiner μ τ f ∧ f ≠ 0 ∧
    ∀ Z : R.kAlgebra, (Z : R.complexLieAlgebra) ∈ Q.ambientNilradical →
      ∀ x, τ.module.lieAction Z (f x) = 0

theorem HasCompactBottom.congr (h : Q.HasCompactBottom μ τ) (he : τ.IsEquivalent σ) :
    Q.HasCompactBottom μ σ := by
  obtain ⟨f,hf,hn,hu⟩ := h
  obtain ⟨e,hk,hl⟩ := he
  refine ⟨e.toLinearMap.comp f, fun k x => ?_, fun hz => hn ?_,fun Z hz x => ?_⟩
  · rw [LinearMap.comp_apply,← map_smul,hf,LinearMap.comp_apply]
    exact hk _ _
  · exact LinearMap.ext fun x => e.injective ((LinearMap.congr_fun hz x).trans (map_zero e).symm)
  · change σ.module.lieAction Z (e.toLinearMap (f x)) = 0
    exact (hl Z (f x)).symm.trans (by rw [hu Z hz,map_zero])

theorem exists_compactBottom_label (hm : finrank ℂ (Q.compactBottom μ X) = 1)
    (hs : IsPairModuleDirectSum X Y) :
    ∃ τ : VoganCompactType.{u,v,0} R, Q.HasCompactBottom μ τ ∧ τ.OccursIn X ∧
      τ.OccursOnceIn X ∧ ∀ a, Q.compactBottom μ (Y a) ≠ ⊥ → τ.OccursIn (Y a) := by
  obtain ⟨b,hb,-⟩ := finrank_eq_one_iff'.mp hm
  obtain ⟨τ,f,hf,hn,hu,ht⟩ := exists_compactBottom_type (Q := Q) (μ := μ) (X := X)
    (fun h => hb (Subtype.ext ((le_of_eq h) b.property)))
  refine ⟨τ,⟨f,hf,hn,hu⟩,ht,occursOnce_of_compactBottom hf hn hu hm ht,fun a => ?_⟩
  obtain ⟨i,p,hi⟩ := hs.compact_retract a
  exact occursIn_of_compactBottom hf hn hu hm ht i p hi

end VoganThetaParabolic

namespace VoganCompactType

theorem occursIn_of_equivalent {μ τ : VoganCompactType.{u,v,0} R}
    (he : μ.IsEquivalent τ) (ht : τ.OccursIn X) : μ.OccursIn X := by
  obtain ⟨e,hk,-⟩ := he
  obtain ⟨g,hg⟩ := ht
  refine ⟨g.comp (e.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ hk),fun h => hg ?_⟩
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  exact DFunLike.congr_fun h y

end VoganCompactType

/-- Sufficient compact bottom conditions for a standard induction to respect the
fine labels of the inducing decomposition. -/
theorem VoganCharacterData.refined_of_compactBottom (γ : VoganCharacterData R)
    {W : ModuleRep.{v,u,max u v w w'} Q.levi.group.harishChandraPair}
    {Z : ι → ModuleRep.{v,u,max u v w w'} Q.levi.group.harishChandraPair}
    (hi : γ.IsInducingPrincipalSeriesDecomposition Q P δ ν W Z)
    (hx : Q.IsStandardInduction W X) (hy : ∀ a, Q.IsStandardInduction (Z a) (Y a))
    (hs : IsPairModuleDirectSum X Y)
    (hz : ∀ a, ∃ μ : VoganCompactType.{u,v,0} Q.levi.group,
      γ.IsFineCompactLabel Q P δ ν μ ∧ μ.OccursIn (Z a))
    (hm : ∀ μ : VoganCompactType.{u,v,0} Q.levi.group, γ.IsFineCompactLabel Q P δ ν μ →
      finrank ℂ (Q.compactBottom μ X) = 1)
    (ht : ∀ μ : VoganCompactType.{u,v,0} Q.levi.group, γ.IsFineCompactLabel Q P δ ν μ →
      ∀ a, μ.OccursIn (Z a) → Q.compactBottom μ (Y a) ≠ ⊥)
    (hu : ∀ (μ μ' : VoganCompactType.{u,v,0} Q.levi.group) (τ : VoganCompactType.{u,v,0} R),
      γ.IsFineCompactLabel Q P δ ν μ → γ.IsFineCompactLabel Q P δ ν μ' → τ.OccursIn X →
      Q.HasCompactBottom μ τ → Q.HasCompactBottom μ' τ → μ.IsEquivalent μ') :
    γ.IsRefinedStandardDecomposition X Y := by
  obtain ⟨D⟩ := hi.1.exists_compactTransfer
  obtain ⟨n,f,hf,hc,he⟩ := VoganCharacterData.HasThetaStableData.fine_representatives.{u,v,0} hi.1
  choose l hb ho hm' ht' using fun a =>
    VoganThetaParabolic.exists_compactBottom_label (hm _ (hf a)) hs
  refine γ.refined_of_transfer D f l hi hx hy hs (fun a => ⟨hf a,?_⟩) hc he ?_ hm'
    (fun a => ((hf a).occursIn_inducing hi).2) ?_ (fun a s h => ht' a s (ht _ (hf a) s h))
  · obtain ⟨b,hb',hn,hk⟩ := hb a
    exact D.isTransfer_of_intertwiner hb' hn hk
  · exact fun a b h => he a b (hu _ _ _ (hf a) (hf b) (ho b) ((hb a).congr h) (hb b))
  · intro s
    obtain ⟨μ,hμ,h⟩ := hz s
    obtain ⟨a,ha⟩ := hc μ hμ
    exact ⟨a,VoganCompactType.occursIn_of_equivalent ha h⟩

end Langlands.RealReductive
