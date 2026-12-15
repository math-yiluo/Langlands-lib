import Langlands.Representation.RealReductive.CuspidalSmallestSubmodule
import Langlands.Representation.RealReductive.VoganStandardComparison
import Langlands.Representation.RealReductive.VoganDirectSumLabels

/-! # Matching indecomposable summands with compact labels -/

noncomputable section
universe u v w z r i j
namespace Langlands.Archimedean.HarishChandraPair.ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {X : ModuleRep.{u,v,w} P} {Y : ModuleRep.{u,v,z} P} {Z : ModuleRep.{u,v,r} P}

/-- The idempotent criterion for indecomposability, with a nonzero carrier. -/
def IsIndecomposable (V : ModuleRep.{u,v,w} P) : Prop :=
  Nontrivial V.Space ∧ ∀ f : Module.End ℂ V.Space, V.Intertwines V f →
    f.comp f = f → f = 0 ∨ f = LinearMap.id

theorem Intertwines.comp_map {f : X.Space →ₗ[ℂ] Y.Space} {g : Y.Space →ₗ[ℂ] Z.Space}
    (hg : Y.Intertwines Z g) (hf : X.Intertwines Y f) : X.Intertwines Z (g.comp f) :=
  ⟨fun k x => (congrArg g (hf.1 k x)).trans (hg.1 k (f x)),
    fun a x => (congrArg g (hf.2 a x)).trans (hg.2 a (f x))⟩

theorem Intertwines.inv {e : X.Space ≃ₗ[ℂ] Y.Space} (he : X.Intertwines Y e.toLinearMap) :
    Y.Intertwines X e.symm.toLinearMap := by
  refine ⟨fun k y => e.injective ?_,fun a y => e.injective ?_⟩
  · exact (e.apply_symm_apply _).trans (((he.1 k (e.symm y)).trans
      (congrArg (Y.groupAction k) (e.apply_symm_apply y))).symm)
  · exact (e.apply_symm_apply _).trans (((he.2 a (e.symm y)).trans
      (congrArg (Y.lieAction a) (e.apply_symm_apply y))).symm)

theorem IsIndecomposable.equivalent_of_retract (h : Y.IsIndecomposable)
    {f : X.Space →ₗ[ℂ] Y.Space} {g : Y.Space →ₗ[ℂ] X.Space}
    (hf : X.Intertwines Y f) (hg : Y.Intertwines X g)
    (hb : Function.Bijective (g.comp f)) (x : X.Space) (hx : x ≠ 0) : X.IsEquivalent Y := by
  let e := LinearEquiv.ofBijective (g.comp f) hb
  have he : X.Intertwines X e.toLinearMap := hg.comp_map hf
  let p := e.symm.toLinearMap.comp g
  have hp : Y.Intertwines X p := he.inv.comp_map hg
  have hl : Function.LeftInverse p f := e.symm_apply_apply
  have hi : (f.comp p).comp (f.comp p) = f.comp p := by
    ext y
    exact congrArg f (hl (p y))
  have hr : f.comp p = LinearMap.id := by
    refine (h.2 _ (hf.comp_map hp) hi).resolve_left fun h0 => ?_
    have hz : f (p (f x)) = 0 := DFunLike.congr_fun h0 (f x)
    rw [hl x] at hz
    exact hx (hl.injective (hz.trans (map_zero f).symm))
  exact ⟨LinearEquiv.ofBijective f ⟨hl.injective,fun y => ⟨p y,DFunLike.congr_fun hr y⟩⟩,hf⟩

variable {ι : Type i} [Fintype ι] {κ : Type j} [Fintype κ]
  {F : ι → ModuleRep.{u,v,w} P} {H : κ → ModuleRep.{u,v,z} P}

theorem Biproduct.exists_equivalent (B : Biproduct X F) (C : Biproduct Y H)
    (h : X.IsEquivalent Y) (a : ι) (ha : IsAdmissibleGKModule (F a).groupAction)
    (V : SmallestSubmodule (F a)) (hh : ∀ b, (H b).IsIndecomposable) :
    ∃ b, (F a).IsEquivalent (H b) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨x,hx,ht⟩ := V.exists_vector ha
  let f (b : κ) := (C.p b).comp (e.toLinearMap.comp (B.j a))
  let g (b : κ) := (B.p a).comp (e.symm.toLinearMap.comp (C.j b))
  have hf (b : κ) : (F a).Intertwines (H b) (f b) := (C.hp b).comp_map (he.comp_map (B.hj a))
  have hg (b : κ) : (H b).Intertwines (F a) (g b) := (B.hp a).comp_map (he.inv.comp_map (C.hj b))
  have htotal : ∑ b, g b (f b x) = x := by
    have hC := DFunLike.congr_fun C.total (e (B.j a x))
    rw [LinearMap.sum_apply,LinearMap.id_apply] at hC
    change ∑ b, B.p a (e.symm ((C.j b).comp (C.p b) (e (B.j a x)))) = x
    rw [← map_sum,← map_sum,hC,e.symm_apply_apply]
    exact DFunLike.congr_fun (B.diag a) x
  obtain ⟨b,hn⟩ : ∃ b, g b (f b x) ≠ 0 := by
    by_contra! hz
    exact hx (htotal.symm.trans (Finset.sum_eq_zero fun b _ => hz b))
  exact ⟨b,(hh b).equivalent_of_retract (hf b) (hg b)
    (ht _ ((hg b).comp_map (hf b)) hn) x hx⟩

end Langlands.Archimedean.HarishChandraPair.ModuleRep

namespace Langlands.RealReductive
open Langlands.Archimedean HarishChandraPair
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {ι : Type i} [Fintype ι] {κ : Type j} [Fintype κ]
  {X : ModuleRep.{v,u,w} R.harishChandraPair} {Y : ModuleRep.{v,u,z} R.harishChandraPair}
  {F : ι → ModuleRep.{v,u,w} R.harishChandraPair} {H : κ → ModuleRep.{v,u,z} R.harishChandraPair}

theorem VoganCompactType.OccursIn.of_moduleEquiv {μ : VoganCompactType.{u,v,r} R}
    (hμ : μ.OccursIn X) (he : X.IsEquivalent Y) : μ.OccursIn Y := by
  obtain ⟨m,hm⟩ := hμ
  obtain ⟨e,hk,hl⟩ := he
  let t := e.toLinearMap.intertwiningMap_of_isIntertwiningMap X.groupAction Y.groupAction hk
  refine ⟨t.comp m,fun hz => hm (Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_))⟩
  have hx : e (m x) = 0 := congrArg (fun f : μ.intertwiners Y => f x) hz
  exact e.injective (hx.trans (map_zero e).symm)

theorem IsPairModuleDirectSum.of_equivalent (h : IsPairModuleDirectSum X F)
    (he : X.IsEquivalent Y) : IsPairModuleDirectSum Y F := by
  obtain ⟨e,he⟩ := he
  obtain ⟨l,hl,hb⟩ := h
  refine ⟨fun a => e.toLinearMap.comp (l a),fun a => he.comp_map (hl a),?_⟩
  simpa only [Function.comp_def,map_sum,LinearMap.comp_apply,LinearEquiv.coe_coe] using
    e.bijective.comp hb

/-- Match a decomposition with smallest submodules against indecomposables
carrying distinguishing compact types of multiplicity one in the whole module. -/
theorem IsPairModuleDirectSum.matching (hf : IsPairModuleDirectSum X F)
    (hh : IsPairModuleDirectSum Y H) (he : X.IsEquivalent Y)
    (hs : ∀ a, IsAdmissibleGKModule (F a).groupAction ∧ Nonempty (ModuleRep.SmallestSubmodule (F a)))
    (hi : ∀ b, (H b).IsIndecomposable)
    (hl : ∀ b, ∃ μ : VoganCompactType.{u,v,0} R, μ.OccursOnceIn Y ∧ μ.OccursIn (H b)) :
    ∃ e : ι ≃ κ, ∀ a, (F a).IsEquivalent (H (e a)) := by
  obtain ⟨B⟩ := ModuleRep.Biproduct.of_bijective hf.choose hf.choose_spec.1 hf.choose_spec.2
  obtain ⟨C⟩ := ModuleRep.Biproduct.of_bijective hh.choose hh.choose_spec.1 hh.choose_spec.2
  choose f h using fun a => B.exists_equivalent C he a (hs a).1 (Classical.choice (hs a).2) hi
  have hf' := hf.of_equivalent he
  have hinj : Function.Injective f := by
    intro a a' haa
    obtain ⟨μ,hm,ho⟩ := hl (f a)
    obtain ⟨b,_,hb⟩ := hf'.unique_piece hm
    have h' := (hb a).mp (ho.of_moduleEquiv (h a).symm)
    rw [haa] at ho
    exact h'.symm.trans ((hb a').mp (ho.of_moduleEquiv (h a').symm))
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨μ,hm,ho⟩ := hl b
    obtain ⟨a,_,ha⟩ := hf'.unique_piece hm
    obtain ⟨b',_,hb⟩ := hh.unique_piece hm
    exact ⟨a,((hb (f a)).mp (((ha a).mpr rfl).of_moduleEquiv (h a))).symm.trans ((hb b).mp ho)⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,h⟩

end Langlands.RealReductive
