import Langlands.Representation.RealReductive.VoganInjectiveResolution
import Langlands.Representation.RealReductive.Vogan.CoinductionKernels
import Langlands.Representation.Archimedean.GKModuleIndependentFamilyFinite

/-! # Derived coinduction for geometric maps of pairs -/

noncomputable section
namespace Langlands.Archimedean.HarishChandraPair
attribute [local instance 100] LieRing.ofAssociativeRing
open ModuleRep
universe u v u' v' w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}
  {i : P.RelativePairHom Q}

namespace ModuleCochainComplex

variable (J : ModuleCochainComplex.{u,v,w} P) (n : ℕ)

/-- Boundaries viewed inside the cycle module. -/
def cycleBoundaries : Submodule ℂ (kerModule (J.d_intertwines n)).Space :=
  (J.boundaries n).comap (LinearMap.ker (J.d n)).subtype

theorem cycleBoundaries_group (k : K) : J.cycleBoundaries n ≤
    (J.cycleBoundaries n).comap ((kerModule (J.d_intertwines n)).groupAction k) := by
  intro x hx
  change x.val ∈ J.boundaries n at hx
  change (J.term n).groupAction k x.val ∈ J.boundaries n
  cases n with
  | zero => change x.val = 0 at hx; rw [hx,map_zero]; exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨y,hy⟩ := hx
    exact ⟨(J.term n).groupAction k y, ((J.d_intertwines n).1 k y).trans (congrArg _ hy)⟩

theorem cycleBoundaries_lie (a : L) : J.cycleBoundaries n ≤
    (J.cycleBoundaries n).comap ((kerModule (J.d_intertwines n)).lieAction a) := by
  intro x hx
  change x.val ∈ J.boundaries n at hx
  change (J.term n).lieAction a x.val ∈ J.boundaries n
  cases n with
  | zero => change x.val = 0 at hx; rw [hx,map_zero]; exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨y,hy⟩ := hx
    exact ⟨(J.term n).lieAction a y, ((J.d_intertwines n).2 a y).trans (congrArg _ hy)⟩

/-- Cohomology with the induced actions of both parts of the pair. -/
def cohomologyModule : ModuleRep.{u,v,w} P where
  Space := (kerModule (J.d_intertwines n)).Space ⧸ J.cycleBoundaries n
  groupAction := (kerModule (J.d_intertwines n)).groupAction.quotient _ (J.cycleBoundaries_group n)
  lieAction := quotientLieAction (kerModule (J.d_intertwines n)).lieAction _ (J.cycleBoundaries_lie n)
  isGKModule := isGKModule_quotient P (kerModule (J.d_intertwines n)).isGKModule _
    (J.cycleBoundaries_group n) (J.cycleBoundaries_lie n)

theorem isCohomology : J.IsCohomology n (J.cohomologyModule n) :=
  ⟨(J.cycleBoundaries n).mkQ,(J.cycleBoundaries n).mkQ_surjective,
    (J.cycleBoundaries n).ker_mkQ,
    fun k x => ⟨((kerModule (J.d_intertwines n)).groupAction k x).property,rfl⟩,
    fun a x => ⟨((kerModule (J.d_intertwines n)).lieAction a x).property,rfl⟩⟩

/-- Given termwise right adjoints, lift every differential through its counit. -/
theorem exists_of_termwise (I : ModuleCochainComplex.{u,v,w} P)
    (V : ℕ → ModuleRep.{u',v',w} Q) (c : ∀ n, (V n).Space →ₗ[ℂ] (I.term n).Space)
    (hc : ∀ n, IsRightAdjointValue i (I.term n) (V n) (c n)) :
    ∃ J : ModuleCochainComplex.{u',v',w} Q, I.IsRightAdjointComplex i J := by
  have hd (n : ℕ) : ∃ d : (V n).Space →ₗ[ℂ] (V (n+1)).Space,
      (V n).Intertwines (V (n+1)) d ∧ (c (n+1)).comp d = (I.d n).comp (c n) :=
    ((hc (n+1)).2.2.2 (V n) ((I.d n).comp (c n))
      (fun k x => (congrArg (I.d n) ((hc n).2.1 k x)).trans ((I.d_intertwines n).1 k _))
      (fun a x => (congrArg (I.d n) ((hc n).2.2.1 a x)).trans ((I.d_intertwines n).2 a _))).exists
  choose d hd he using hd
  have hz (n : ℕ) : (d (n+1)).comp (d n) = 0 := by
    apply ((hc (n+2)).2.2.2 (V n) 0 (fun _ _ => by simp) (fun _ _ => by simp)).unique
    · refine ⟨(hd (n+1)).comp (hd n),?_⟩
      rw [← LinearMap.comp_assoc,he,LinearMap.comp_assoc,he,← LinearMap.comp_assoc,
        I.d_comp_d,LinearMap.zero_comp]
    · exact ⟨intertwines_zero _ _,LinearMap.comp_zero _⟩
  exact ⟨⟨V,d,hd,hz⟩,c,hc,he⟩

theorem exists_rightAdjointComplex (hi : i.IsGeometric)
    (I : ModuleCochainComplex.{u,v,max u' v' w} P) :
    ∃ J : ModuleCochainComplex.{u',v',max u' v' w} Q, I.IsRightAdjointComplex i J := by
  choose V c hc using fun n => exists_rightAdjointValue.{u',v',w,u,v} hi (I.term n)
  exact I.exists_of_termwise V c hc

end ModuleCochainComplex

theorem exists_derivedRightAdjointValue (hi : i.IsGeometric) (n : ℕ)
    (V : ModuleRep.{u,v,max u v u' v' w} P) :
    ∃ H : ModuleRep.{u',v',max u v u' v' w} Q, IsDerivedRightAdjointValue i n V H := by
  obtain ⟨J,hJ⟩ := ModuleCochainComplex.exists_rightAdjointComplex.{u,v,u',v',max u v w}
    hi (injectiveResolution.{u,v,max u' v' w} V)
  exact ⟨J.cohomologyModule n,(injectiveResolution.{u,v,max u' v' w} V),J,
    isInjectiveResolution.{u,v,max u' v' w} V,hJ,J.isCohomology n⟩

universe u'' v''
variable {K'' : Type u''} [Group K''] [TopologicalSpace K'']
  {L'' : Type v''} [LieRing L''] [LieAlgebra ℂ L''] {S : HarishChandraPair K'' L''}
  {j : Q.RelativePairHom S}

theorem exists_cohomologicallyInducedFromTwist (hi : i.IsGeometric) (hj : j.IsGeometric)
    (n : ℕ) (V : ModuleRep.{u,v,max u' v' u'' v'' w} P) :
    ∃ H : ModuleRep.{u'',v'',max u' v' u'' v'' w} S,
      IsCohomologicallyInducedFromTwist i j n V H := by
  obtain ⟨C,c,hc⟩ := exists_rightAdjointValue.{u',v',max u'' v'' w,u,v} hi V
  obtain ⟨H,hH⟩ := exists_derivedRightAdjointValue.{u',v',u'',v'',w} hj n C
  exact ⟨H,C,c,hc,hH⟩

end Langlands.Archimedean.HarishChandraPair
