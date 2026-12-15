import Langlands.Representation.RealReductive.VoganCompactProjection
import Langlands.Representation.RealReductive.VoganCompactRootSigns

/-! # Compact transfer from a one-dimensional space of bottom maps -/

noncomputable section
namespace Langlands.RealReductive
open Langlands.Archimedean.HarishChandraPair Module
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w w' z z'
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {Q : VoganThetaParabolic R} {C : VoganCartan R}
  {μ : VoganCompactType.{u,v,z} Q.levi.group} {τ : VoganCompactType.{u,v,z'} R}
  {X : ModuleRep.{v,u,w} R.harishChandraPair} {Y : ModuleRep.{v,u,w'} R.harishChandraPair}

namespace VoganThetaParabolic

/-- Maps from the determinant twist of a compact Levi type to the compact
nilradical invariants in the ambient module. -/
def compactBottom (Q : VoganThetaParabolic R) (μ : VoganCompactType.{u,v,z} Q.levi.group)
    (X : ModuleRep.{v,u,w} R.harishChandraPair) : Submodule ℂ (μ.module.Space →ₗ[ℂ] X.Space) where
  carrier := {f | (∀ k x, Q.transferDeterminant k • f (μ.module.groupAction k x) =
    X.groupAction (Q.levi.compactInclusion k) (f x)) ∧
    ∀ Z : R.kAlgebra, (Z : R.complexLieAlgebra) ∈ Q.ambientNilradical →
      ∀ x, X.lieAction Z (f x) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    exact ⟨fun k x => by simp only [LinearMap.add_apply,smul_add,hf,hg,map_add],
      fun Z hz x => by simp only [LinearMap.add_apply,map_add,hf' Z hz,hg' Z hz,add_zero]⟩
  smul_mem' := by
    rintro c f ⟨hf,hf'⟩
    exact ⟨fun k x => by rw [LinearMap.smul_apply,smul_comm,hf,LinearMap.smul_apply,map_smul],
      fun Z hz x => by rw [LinearMap.smul_apply,map_smul,hf' Z hz,smul_zero]⟩

theorem compactBottom_map {f : μ.module.Space →ₗ[ℂ] X.Space}
    (hf : f ∈ Q.compactBottom μ X) (g : X.groupAction.IntertwiningMap Y.groupAction) :
    g.toLinearMap.comp f ∈ Q.compactBottom μ Y := by
  have hd := (VoganCompactType.restriction_differential X).intertwine_lie
    (VoganCompactType.restriction_differential Y) g
  constructor
  · intro k x
    rw [LinearMap.comp_apply,← map_smul,hf.1,LinearMap.comp_apply]
    exact g.isIntertwining _ _ _ _
  · intro Z hz x
    change Y.lieAction Z (g (f x)) = 0
    exact (hd Z (f x)).symm.trans (by change g (X.lieAction Z (f x)) = 0; rw [hf.2 Z hz,map_zero])

theorem exists_compactBottom_type (h : Q.compactBottom μ X ≠ ⊥) :
    ∃ (τ : VoganCompactType.{u,v,0} R) (f : μ.module.Space →ₗ[ℂ] τ.module.Space),
      Q.IsTwistedIntertwiner μ τ f ∧ f ≠ 0 ∧
      (∀ Z : R.kAlgebra, (Z : R.complexLieAlgebra) ∈ Q.ambientNilradical →
        ∀ x, τ.module.lieAction Z (f x) = 0) ∧ τ.OccursIn X := by
  obtain ⟨a,ha,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨x,hx⟩ : ∃ x, a x ≠ 0 := by
    by_contra! he
    exact hn (LinearMap.ext he)
  obtain ⟨τ,e,he⟩ := VoganCompactType.exists_projection X _ hx
  refine ⟨τ,e.proj.toLinearMap.comp a,fun k y => ?_,?_,fun Z hz y => ?_,e.incl,?_⟩
  · rw [LinearMap.comp_apply,← map_smul,ha.1,LinearMap.comp_apply]
    exact e.proj.isIntertwining _ _ _ _
  · exact fun h => he (LinearMap.congr_fun h x)
  · change τ.module.lieAction Z (e.proj (a y)) = 0
    rw [← τ.projection_lie X,ha.2 Z hz,map_zero]
  · intro h
    have hv := e.left_inv (e.proj (a x))
    rw [h] at hv
    exact he (hv.symm.trans (map_zero e.proj))

theorem compactBottom_incl {f : μ.module.Space →ₗ[ℂ] τ.module.Space}
    (hf : Q.IsTwistedIntertwiner μ τ f)
    (hu : ∀ Z : R.kAlgebra, (Z : R.complexLieAlgebra) ∈ Q.ambientNilradical →
      ∀ x, τ.module.lieAction Z (f x) = 0) (g : τ.intertwiners X) :
    g.toLinearMap.comp f ∈ Q.compactBottom μ X := by
  constructor
  · intro k x
    rw [LinearMap.comp_apply,← map_smul,hf,LinearMap.comp_apply]
    exact g.isIntertwining _ _ _ _
  · intro Z hz x
    change X.lieAction Z (g (f x)) = 0
    rw [← τ.intertwiner_lie X,hu Z hz,map_zero]

end VoganThetaParabolic

namespace VoganCompactType

theorem injective_intertwiner {g : τ.intertwiners X} (hg : g ≠ 0) : Function.Injective g := by
  change Function.Injective g.toLinearMap
  apply LinearMap.ker_eq_bot.mp
  refine (τ.group_irreducible _ ?_).resolve_right fun h => hg
    (Representation.IntertwiningMap.ext (LinearMap.ker_eq_top.mp h))
  intro k x hx
  change g (τ.module.groupAction k x) = 0
  change g x = 0 at hx
  rw [g.isIntertwining,hx,map_zero]

theorem comp_ne_zero {g : τ.intertwiners X} (hg : g ≠ 0)
    {f : μ.module.Space →ₗ[ℂ] τ.module.Space} (hn : f ≠ 0) : g.toLinearMap.comp f ≠ 0 := by
  intro h
  exact hn (LinearMap.ext fun x => injective_intertwiner hg
    ((LinearMap.congr_fun h x).trans (map_zero g).symm))

end VoganCompactType

namespace VoganThetaParabolic
variable {f : μ.module.Space →ₗ[ℂ] τ.module.Space} (hf : Q.IsTwistedIntertwiner μ τ f)
    (hn : f ≠ 0) (hu : ∀ Z : R.kAlgebra, (Z : R.complexLieAlgebra) ∈ Q.ambientNilradical →
      ∀ x, τ.module.lieAction Z (f x) = 0) (hm : finrank ℂ (Q.compactBottom μ X) = 1)
include hf hn hu hm

theorem occursOnce_of_compactBottom (ht : τ.OccursIn X) : τ.OccursOnceIn X := by
  obtain ⟨g,hg⟩ := ht
  refine finrank_eq_one_iff'.mpr ⟨g,hg,fun j => ?_⟩
  let a : Q.compactBottom μ X := ⟨_,compactBottom_incl hf hu g⟩
  have ha : a ≠ 0 := fun h => VoganCompactType.comp_ne_zero hg hn (congrArg Subtype.val h)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' a ha).mp hm ⟨_,compactBottom_incl hf hu j⟩
  refine ⟨c,?_⟩
  rw [← sub_eq_zero]
  by_contra he
  apply VoganCompactType.comp_ne_zero he hn
  ext x
  change c • g (f x) - j (f x) = 0
  exact sub_eq_zero.mpr (LinearMap.congr_fun (congrArg Subtype.val hc) x)

theorem occursIn_of_compactBottom (ht : τ.OccursIn X)
    (i : Y.groupAction.IntertwiningMap X.groupAction)
    (p : X.groupAction.IntertwiningMap Y.groupAction) (hi : Function.LeftInverse p i)
    (hy : Q.compactBottom μ Y ≠ ⊥) : τ.OccursIn Y := by
  obtain ⟨g,hg⟩ := ht
  obtain ⟨b,hb,hbn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hy
  let a : Q.compactBottom μ X := ⟨_,compactBottom_incl hf hu g⟩
  have ha : a ≠ 0 := fun h => VoganCompactType.comp_ne_zero hg hn (congrArg Subtype.val h)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' a ha).mp hm ⟨_,compactBottom_map hb i⟩
  refine ⟨p.comp g,fun h => hbn (LinearMap.ext fun x => ?_)⟩
  have he : c • g (f x) = i (b x) := LinearMap.congr_fun (congrArg Subtype.val hc) x
  have hz : p (g (f x)) = 0 := DFunLike.congr_fun h (f x)
  rw [← hi (b x),← he,map_smul,hz,smul_zero,LinearMap.zero_apply]

end VoganThetaParabolic

/-- A one-dimensional space of bottom maps yields a transferred type of
multiplicity one. A split summand carries it if its bottom space is nonzero. -/
theorem VoganCompactTransfer.exists_transfer_of_compactBottom (D : VoganCompactTransfer Q C)
    (hm : finrank ℂ (Q.compactBottom μ X) = 1) :
    ∃ τ : VoganCompactType.{u,v,0} R, D.IsTransfer μ τ ∧ τ.OccursOnceIn X ∧
      ∀ (Y : ModuleRep.{v,u,w'} R.harishChandraPair)
        (i : Y.groupAction.IntertwiningMap X.groupAction)
        (p : X.groupAction.IntertwiningMap Y.groupAction), Function.LeftInverse p i →
        Q.compactBottom μ Y ≠ ⊥ → τ.OccursIn Y := by
  have hb : Q.compactBottom μ X ≠ ⊥ := by
    intro h
    obtain ⟨a,ha,-⟩ := finrank_eq_one_iff'.mp hm
    apply ha
    apply Subtype.ext
    exact (show a.val ∈ (⊥ : Submodule ℂ (μ.module.Space →ₗ[ℂ] X.Space)) from
      (le_of_eq h) a.property)
  obtain ⟨τ,f,hf,hn,hu,ht⟩ := VoganThetaParabolic.exists_compactBottom_type hb
  exact ⟨τ,D.isTransfer_of_intertwiner hf hn hu,
    VoganThetaParabolic.occursOnce_of_compactBottom hf hn hu hm ht,
    fun _ => VoganThetaParabolic.occursIn_of_compactBottom hf hn hu hm ht⟩

end Langlands.RealReductive
