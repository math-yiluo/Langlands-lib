import Langlands.Representation.RealReductive.VoganTestResolution
import Langlands.Representation.RealReductive.VoganCompactTest
import Langlands.Representation.RealReductive.VoganBottomCochains
import Langlands.Representation.RealReductive.VoganStandardComposite

/-! # Bottom multiplicities from a resolution of the compact test -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open Langlands.Archimedean.HarishChandraPair ModuleRep VoganThetaParabolic
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,0} Q.levi.group} {τ : VoganCompactType.{u,v,0} R}

namespace VoganThetaParabolic

/-- A projective resolution of the restricted induced test whose terms
represent the spaces of relative compact cochains. -/
structure CompactResolution (Q : VoganThetaParabolic R) (τ : VoganCompactType.{u,v,0} R) where
  complex : TestResolution (τ.projectiveModule.restrictAlong Q.zuckermanMap Q.zuckermanMap_isGeometric)
  projective : ∀ n, IsProjectiveTest.{v,u,u,max u v w} (complex.term n)
  cochains : ∀ (C : ModuleRep.{v,u,max u v w} Q.intermediatePair) (n : ℕ),
    (complex.term n).arrows C ≃ₗ[ℂ] Q.compactCochains τ C n

variable {C : ModuleRep.{v,u,max u v w} Q.intermediatePair}
  {X : ModuleRep.{v,u,max u v w} R.harishChandraPair}
  {W : ModuleRep.{v,u,max u v w} Q.levi.group.harishChandraPair}

theorem CompactResolution.equiv (E : CompactResolution.{u,v,w} Q τ)
    (hd : IsDerivedRightAdjointValue Q.zuckermanMap Q.degree C X)
    (hz : ∀ n, n ≠ Q.degree → Q.compactCochains τ C n = ⊥) :
    Nonempty (τ.intertwiners X ≃ₗ[ℂ] Q.compactCochains τ C Q.degree) := by
  have h (n : ℕ) (hn : n ≠ Q.degree) (f : (E.complex.term n).arrows C) : f = 0 := by
    apply (E.cochains C n).map_eq_zero_iff.mp
    apply Subtype.ext
    exact (hz n hn).le ((E.cochains C n f).property)
  obtain ⟨a⟩ := IsDerivedRightAdjointValue.test_resolution.{v,u,u,max v w,v,u} hd
    Q.zuckermanMap_isGeometric τ.projectiveModule
    τ.projectiveModule_projective E.complex E.projective h
  exact ⟨(τ.testEquiv X).symm.trans (a.trans (E.cochains C Q.degree))⟩

/-- Compute the entire bottom multiplicity space under the grading hypothesis. -/
theorem BottomTest.intertwiners_equiv (h : Q.HasRootGeometry γ.cartan γ.weight)
    (D : BottomTest γ Q μ τ h.bottomValue) (E : CompactResolution.{u,v,w} Q τ)
    (hw : γ.HasGradingScalar Q W) (hx : Q.IsStandardInduction W X) :
    Nonempty (τ.intertwiners X ≃ₗ[ℂ] μ.intertwiners W) := by
  obtain ⟨V,hv,C,e,he,hd⟩ := hx
  have hc : C.IsEquivalent (Coinduced.moduleRep Q V) :=
    ⟨Coinduced.realization.{u,v,max v w} Q he,Coinduced.transpose_intertwines Q V C e he.2.1 he.2.2.1⟩
  obtain ⟨a⟩ := E.equiv (hd.change_input hc.symm) (fun _ hn => D.compactCochains_eq_bot h hw hv hn)
  obtain ⟨b⟩ := D.compactCochains_equiv h hw hv
  exact ⟨a.trans b⟩

end VoganThetaParabolic

theorem VoganCharacterData.HasThetaStableData.refined_of_compactResolution
    (h : γ.HasThetaStableData Q P δ ν)
    (ht : ∀ μ : VoganCompactType.{u,v,0} Q.levi.group,
      γ.IsFineCompactLabel Q P δ ν μ → ∃ τ, Q.HasCompactBottom μ τ)
    (hr : ∀ τ : VoganCompactType.{u,v,0} R, Nonempty (CompactResolution.{u,v,w} Q τ)) :
    γ.IsRefinedStandardDecomposition (VoganCharacterData.HasThetaStableData.coveredFamily.{u,v,w} h).total
      (VoganCharacterData.HasThetaStableData.coveredFamily.{u,v,w} h).pieces := by
  apply h.coveredFamily_refined ht
  intro μ τ D W X hw hx hm
  obtain ⟨E⟩ := hr τ
  obtain ⟨a⟩ := D.intertwiners_equiv h.1 E hw hx
  exact a.finrank_eq.trans hm

end Langlands.RealReductive
