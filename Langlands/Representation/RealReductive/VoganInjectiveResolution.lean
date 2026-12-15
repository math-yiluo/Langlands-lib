import Langlands.Representation.RealReductive.VoganWordCoefficients
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Injective resolutions of modules of a Harish-Chandra pair -/

noncomputable section
namespace Langlands.Archimedean.HarishChandraPair.ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {E : Type (max u v w)} [AddCommGroup E] [Module ℂ E]
  {X Y : ModuleRep.{u,v,max u v w} P}

/-- The right adjoint of the forgetful functor to complex vector spaces. -/
def cofree (P : HarishChandraPair K L) (E : Type (max u v w)) [AddCommGroup E] [Module ℂ E] :
    ModuleRep.{u,v,max u v w} P :=
  wordSpace.rep (fun (T : ModuleRep.{u,v,max u v w} P) (_ : T.Space →ₗ[ℂ] E) => True)

namespace cofree

def counit (P : HarishChandraPair K L) (E : Type (max u v w)) [AddCommGroup E] [Module ℂ E] :
    (cofree P E).Space →ₗ[ℂ] E := wordSpace.eval
      (fun (T : ModuleRep.{u,v,max u v w} P) (_ : T.Space →ₗ[ℂ] E) => True)

def lift (X : ModuleRep.{u,v,max u v w} P) (f : X.Space →ₗ[ℂ] E) :
    X.Space →ₗ[ℂ] (cofree P E).Space :=
  wordSpace.lift (fun (T : ModuleRep.{u,v,max u v w} P) (_ : T.Space →ₗ[ℂ] E) => True)
    (T := X) (f := f) trivial

theorem intertwines (X : ModuleRep.{u,v,max u v w} P) (f : X.Space →ₗ[ℂ] E) :
    X.Intertwines (cofree P E) (lift X f) :=
  wordSpace.lift_intertwines (fun (T : ModuleRep.{u,v,max u v w} P) (_ : T.Space →ₗ[ℂ] E) => True)
    (T := X) (f := f) trivial

theorem counit_lift (X : ModuleRep.{u,v,max u v w} P) (f : X.Space →ₗ[ℂ] E) :
    (counit P E).comp (lift X f) = f := rfl

theorem unique {g : X.Space →ₗ[ℂ] (cofree P E).Space} (hg : X.Intertwines (cofree P E) g)
    {f : X.Space →ₗ[ℂ] E} (he : (counit P E).comp g = f) : g = lift X f :=
  wordSpace.unique_lift (fun (T : ModuleRep.{u,v,max u v w} P) (_ : T.Space →ₗ[ℂ] E) => True)
    (T := X) (f := f) trivial g hg he

theorem injective (P : HarishChandraPair K L) (E : Type (max u v w)) [AddCommGroup E] [Module ℂ E] :
    (cofree P E).IsInjective := by
  intro X Y i f hi hinj hf
  obtain ⟨p,hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let l := ((counit P E).comp f).comp p
  let g := lift Y l
  have hg := intertwines Y l
  refine ⟨g,hg,?_⟩
  have h : X.Intertwines (cofree P E) (g.comp i) :=
    ⟨fun k x => (congrArg g (hi.1 k x)).trans (hg.1 k _),
      fun a x => (congrArg g (hi.2 a x)).trans (hg.2 a _)⟩
  have he : (counit P E).comp (g.comp i) = (counit P E).comp f := by
    rw [← LinearMap.comp_assoc,counit_lift]
    unfold l
    rw [LinearMap.comp_assoc,hp,LinearMap.comp_id]
  exact (unique h he).trans (unique hf rfl).symm

end cofree

/-- The preceding map into an injective term. Its image determines the next differential. -/
structure ResolutionStep (P : HarishChandraPair K L) where
  source : ModuleRep.{u,v,max u v w} P
  target : ModuleRep.{u,v,max u v w} P
  f : source.Space →ₗ[ℂ] target.Space
  intertwines : source.Intertwines target f
  injective : target.IsInjective

namespace ResolutionStep

variable (s : ResolutionStep.{u,v,w} P)

def initial (X : ModuleRep.{u,v,max u v w} P) : ResolutionStep.{u,v,w} P where
  source := X
  target := cofree P X.Space
  f := cofree.lift X LinearMap.id
  intertwines := cofree.intertwines _ _
  injective := cofree.injective _ _

def nextStep : ResolutionStep.{u,v,w} P where
  source := s.target
  target := cofree P (s.target.Space ⧸ LinearMap.range s.f)
  f := cofree.lift s.target (LinearMap.range s.f).mkQ
  intertwines := cofree.intertwines _ _
  injective := cofree.injective _ _

theorem exact_step : LinearMap.range s.f = LinearMap.ker s.nextStep.f := by
  let E := s.target.Space ⧸ LinearMap.range s.f
  let d := cofree.lift s.target (LinearMap.range s.f).mkQ
  have hd := cofree.intertwines s.target (LinearMap.range s.f).mkQ
  have he : (cofree.counit P E).comp (d.comp s.f) = 0 := by
    rw [← LinearMap.comp_assoc,cofree.counit_lift,← LinearMap.range_le_ker_iff,Submodule.ker_mkQ]
  have h : s.source.Intertwines (cofree.{u,v,w} P E) (d.comp s.f) :=
    ⟨fun k x => (congrArg d (s.intertwines.1 k x)).trans (hd.1 k _),
      fun a x => (congrArg d (s.intertwines.2 a x)).trans (hd.2 a _)⟩
  have hz : s.source.Intertwines (cofree.{u,v,w} P E) 0 :=
    ⟨fun _ _ => by simp,fun _ _ => by simp⟩
  refine le_antisymm (LinearMap.range_le_ker_iff.mpr ((cofree.unique.{u,v,w} h he).trans
    (cofree.unique.{u,v,w} hz (LinearMap.comp_zero _)).symm)) ?_
  intro x hx
  change d x = 0 at hx
  have hx' : x ∈ LinearMap.ker (LinearMap.range s.f).mkQ := by
    rw [← cofree.counit_lift s.target (LinearMap.range s.f).mkQ]
    exact (congrArg (cofree.counit P E) hx).trans (map_zero _)
  rwa [Submodule.ker_mkQ] at hx'

end ResolutionStep

variable (X : ModuleRep.{u,v,max u v w} P)

def resolutionStep : ℕ → ResolutionStep.{u,v,w} P
  | 0 => ResolutionStep.initial X
  | n+1 => (resolutionStep n).nextStep

def injectiveResolution : ModuleCochainComplex.{u,v,max u v w} P where
  term n := (X.resolutionStep n).target
  d n := (X.resolutionStep n).nextStep.f
  d_intertwines n := (X.resolutionStep n).nextStep.intertwines
  d_comp_d n := LinearMap.range_le_ker_iff.mp (X.resolutionStep (n+1)).exact_step.le

theorem isInjectiveResolution : X.injectiveResolution.IsInjectiveResolution X := by
  refine ⟨fun n => (X.resolutionStep n).injective,(ResolutionStep.initial X).f,
    (ResolutionStep.initial X).intertwines,?_,(ResolutionStep.initial X).exact_step,
    fun n => (X.resolutionStep (n+1)).exact_step⟩
  exact Function.LeftInverse.injective (g := cofree.counit P X.Space) (fun _ => rfl)

end Langlands.Archimedean.HarishChandraPair.ModuleRep
