import Langlands.Representation.RealReductive.VoganInducingScalar

/-! # Testing a refined decomposition on compact types with a given bottom -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open VoganLieResolution VoganThetaParabolic Langlands.Archimedean.HarishChandraPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,0} Q.levi.group} {τ : VoganCompactType.{u,v,0} R}
local notation "Z" => γ.compactGradingPoint
local notation "Ad" => R.compactPair.ad

namespace VoganThetaParabolic

/-- A compact type with a twisted Levi embedding accounting for the entire
upper end of its grading spectrum. -/
structure BottomTest (γ : VoganCharacterData R) (Q : VoganThetaParabolic R)
    (μ : VoganCompactType.{u,v,0} Q.levi.group) (τ : VoganCompactType.{u,v,0} R) (z : ℂ) where
  f : μ.module.Space →ₗ[ℂ] τ.module.Space
  twisted : Q.IsTwistedIntertwiner μ τ f
  nonzero : f ≠ 0
  killed : ∀ Y : R.kAlgebra, Y.val ∈ Q.ambientNilradical → ∀ x, τ.module.lieAction Y (f x) = 0
  top : (τ.module.lieAction γ.compactGradingPoint).eigenspace z = LinearMap.range f
  spans : LinearMap.range f ⊔ lowerSpectrum (τ.module.lieAction γ.compactGradingPoint) z.re = ⊤

variable {z : ℂ}

theorem BottomTest.hasCompactBottom (D : BottomTest γ Q μ τ z) : Q.HasCompactBottom μ τ :=
  ⟨D.f,D.twisted,D.nonzero,D.killed⟩

theorem BottomTest.isCompl (D : BottomTest γ Q μ τ z) :
    IsCompl (LinearMap.range D.f) (lowerSpectrum (τ.module.lieAction (Z)) z.re) := by
  refine ⟨?_,codisjoint_iff.mpr D.spans⟩
  rw [← D.top]
  exact eigenspace_disjoint_lowerSpectrum _ _

theorem BottomSpectrum.exists_test (hs : BottomSpectrum γ Q μ z)
    (h : Q.HasRootGeometry γ.cartan γ.weight) (hb : Q.HasCompactBottom μ τ) :
    Nonempty (BottomTest γ Q μ τ z) := by
  obtain ⟨f,hf,hn,hu⟩ := hb
  have htop := hs.eigenspace_eq h hf hn hu
  refine ⟨⟨f,hf,hn,hu,htop,?_⟩⟩
  let W := actionHull τ.module.lieAction (LinearMap.range f) Set.univ
  apply τ.eq_top_of_aligned γ.gradingGenerator (W := W)
    (ne_bot_of_le_ne_bot (mt LinearMap.range_eq_bot.mp hn) le_actionHull)
    (fun Y _ hx => actionHull_action (Set.mem_univ Y) hx)
  intro k ha x hx
  by_cases he : Ad k (Z) = Z
  · obtain ⟨_,_,_,_,_,_,_,_,hd,_,_,_⟩ := joint_compact_bases γ.gradingGenerator γ.gradingGenerator
      (lie_self _)
    have hl : W ≤ LinearMap.range f ⊔ lowerSpectrum (τ.module.lieAction (Z)) z.re :=
      hd.hull_le (le_of_eq htop.symm) fun i hr => hf.stable_range h hu _ _ hr (hd i)
    obtain ⟨y,hy,v,hv,rfl⟩ := Submodule.mem_sup.mp (hl hx)
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,hf.fixed_range h k he _ hy,_,
      τ.lowerSpectrum_inv _ k _ _ (by rw [he]; exact hv),rfl⟩
  · have hc : ⁅Z,Ad k (Z)⁆ = 0 := by rw [← lie_skew,neg_eq_zero]; exact ha.commute
    obtain ⟨Y,hy⟩ := h.compactLift hc
    let X : R.realKAlgebra := ⟨R.maximalCompactAdjoint k γ.gradingGenerator.val,
      R.maximalCompactAdjoint_mem_realKAlgebra k γ.gradingGenerator.property⟩
    obtain ⟨_,_,_,_,_,_,_,_,hd,hf',_,_⟩ := joint_compact_bases γ.gradingGenerator X ha.commute
    apply Submodule.mem_sup_right
    apply τ.lowerSpectrum_inv
    refine ha.hull_le hd hf' (fun i hr => hf.stable_range h hu _ _ hr (hd i)) ?_ hx
    apply τ.le_lowerSpectrum X
    · rintro _ ⟨y,rfl⟩
      change τ.module.lieAction (Ad k (Z)) (f y) ∈ _
      rw [← hy,hf.lie]
      exact (LinearMap.range f).add_mem (LinearMap.mem_range_self f _)
        ((LinearMap.range f).smul_mem _ (LinearMap.mem_range_self f _))
    · rintro _ ⟨y,rfl⟩ hny a hey
      change τ.module.lieAction (Ad k (Z)) (f y) = _ at hey
      rw [← hy,hf.lie] at hey
      have hey' : μ.module.lieAction Y y = (a - Q.transferTrace Y) • y := by
        apply hf.injective hn
        rw [map_smul,sub_smul,eq_sub_iff_add_eq]; exact hey
      have ht := hs.strict k ha he Y hy y (fun h0 => hny (h0 ▸ map_zero f)) _ hey'
      rwa [sub_add_cancel] at ht

end VoganThetaParabolic

namespace VoganCharacterData.HasThetaStableData
variable (h : γ.HasThetaStableData Q P δ ν)

/-- A compact bottom for each fine label, together with preservation of
multiplicity one on the inducing modules with the specified central scalar,
suffices for the refined decomposition of the covered family. -/
theorem coveredFamily_refined
    (ht : ∀ μ : VoganCompactType.{u,v,0} Q.levi.group,
      γ.IsFineCompactLabel Q P δ ν μ → ∃ τ, Q.HasCompactBottom μ τ)
    (hm : ∀ (μ : VoganCompactType.{u,v,0} Q.levi.group) (τ : VoganCompactType.{u,v,0} R),
      BottomTest γ Q μ τ h.1.bottomValue →
      ∀ (W : ModuleRep.{v,u,max u v w} Q.levi.group.harishChandraPair)
        (X : ModuleRep.{v,u,max u v w} R.harishChandraPair),
      γ.HasGradingScalar Q W → Q.IsStandardInduction W X → μ.OccursOnceIn W → τ.OccursOnceIn X) :
    γ.IsRefinedStandardDecomposition (coveredFamily.{u,v,w} h).total (coveredFamily.{u,v,w} h).pieces := by
  let F := coveredFamily.{u,v,w} h
  obtain ⟨D⟩ := h.exists_compactTransfer
  obtain ⟨n,f,hf,hc,he⟩ := fine_representatives.{u,v,0} h
  choose l hb using fun a => ht _ (hf a)
  have T (a : Fin n) : BottomTest γ Q (f a) (l a) h.1.bottomValue :=
    Classical.choice ((hf a).bottomSpectrum.exists_test h.1 (hb a))
  refine γ.refined_of_transfer D f l F.decomposition F.standard F.summands F.sum
    (fun a => ⟨hf a,D.isTransfer_of_intertwiner (T a).twisted (T a).nonzero (T a).killed⟩)
    hc he ?_ ?_ (fun a => ((hf a).occursIn_inducing F.decomposition).2) ?_ ?_
  · exact fun a b e => he a b ((hf a).equivalent_of_compactBottom (hf b) ((hb a).congr e) (hb b))
  · exact fun a => hm _ _ (T a) _ _ F.decomposition.gradingScalar F.standard
      ((hf a).occursOnceIn_inducing F.decomposition)
  · intro s
    obtain ⟨μ,hμ,ho⟩ := coveredFamily_covered.{u,v,w} h s
    obtain ⟨a,ha⟩ := hc μ hμ
    exact ⟨a,VoganCompactType.occursIn_of_equivalent ha ho⟩
  · intro a s ho
    obtain rfl := (F.inducingIndex_iff (hf a) s).mp ho
    have hm' := hm _ _ (T a) _ _ (F.decomposition.gradingScalar_piece _) (F.summands _)
      (F.inducingIndex_once (hf a))
    obtain ⟨g,hg,_⟩ := finrank_eq_one_iff'.mp hm'
    exact ⟨g,hg⟩
end VoganCharacterData.HasThetaStableData
end Langlands.RealReductive
