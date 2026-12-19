import Langlands.Representation.RealReductive.VoganPairArrows
import Langlands.Representation.RealReductive.VoganExactCohomology

/-! # Cohomology tested by spaces of pair module maps -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair
open ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v t w z u' v'
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}
  {T : ModuleRep.{u,v,t} P} {H : Type z} [AddCommGroup H] [Module ℂ H]

/-- Projectivity for test objects, allowing a different universe for the targets. -/
def ModuleRep.IsProjectiveTest (T : ModuleRep.{u,v,t} P) : Prop :=
  ∀ {X Y : ModuleRep.{u,v,w} P} {p : X.Space →ₗ[ℂ] Y.Space}, X.Intertwines Y p →
    ∀ f : T.arrows Y, (∀ x, f.val x ∈ LinearMap.range p) → ∃ g : T.arrows X, p.comp g.val = f.val

/-- Make a family of lifts through a linear map depend linearly on a parameter. -/
theorem lift_linear_family {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (p : U →ₗ[ℂ] V) (f : H →ₗ[ℂ] V) (h : ∀ x, f x ∈ LinearMap.range p) :
    ∃ g : H →ₗ[ℂ] U, ∀ x, p (g x) = f x := by
  obtain ⟨g,hg⟩ := Module.projective_lifting_property p.rangeRestrict
    (f.codRestrict (LinearMap.range p) h) (LinearMap.range_eq_top.mp p.range_rangeRestrict)
  exact ⟨g,fun x => congrArg Subtype.val (LinearMap.congr_fun hg x)⟩

namespace ModuleCochainComplex
variable (I : ModuleCochainComplex.{u,v,w} P)

/-- A boundary in the complex of maps out of a fixed test. -/
def MapBoundary (T : ModuleRep.{u,v,t} P) : (n : ℕ) → T.arrows (I.term n) → Prop
  | 0, f => f = 0
  | n+1, f => ∃ g : T.arrows (I.term n), (I.d n).comp g.val = f.val

/-- Linear representatives parametrized by `H`, unique modulo boundaries. -/
def HasMapCohomology (T : ModuleRep.{u,v,t} P) (n : ℕ) (H : Type z)
    [AddCommGroup H] [Module ℂ H] : Prop :=
  ∃ r : H →ₗ[ℂ] T.arrows (I.term n), (∀ x, (I.d n).comp (r x).val = 0) ∧
    ∀ f : T.arrows (I.term n), (I.d n).comp f.val = 0 →
      ∃! x : H, I.MapBoundary T n (f - r x)

variable {I} {n : ℕ}

theorem mapBoundary_iff (f : T.arrows (I.term n)) : I.MapBoundary T n f ↔
    ∃ g : T.arrows (I.term (n-1)), ((LinearMap.ker (I.d n)).subtype.comp (I.toCycles n)).comp g.val = f.val := by
  cases n with
  | zero =>
    simp only [MapBoundary,toCycles,LinearMap.comp_zero,LinearMap.zero_comp]
    exact ⟨fun h => ⟨0,by rw [h]; rfl⟩,fun ⟨_,h⟩ => Subtype.ext h.symm⟩
  | succ n => rfl

/-- A cocycle with values in a pair module complex, viewed as a map to its cycles. -/
def cycleArrow (f : T.arrows (I.term n)) (hf : (I.d n).comp f.val = 0) :
    T.arrows (kerModule (I.d_intertwines n)) :=
  ⟨f.val.codRestrict _ (fun x => LinearMap.mem_ker.mpr (LinearMap.congr_fun hf x)),
    fun k x => Subtype.ext ((arrows.intertwines f).1 k x),
    fun a x => Subtype.ext ((arrows.intertwines f).2 a x)⟩

variable {X : ModuleRep.{u,v,w} P}

theorem IsCohomology.mapCohomology (h : I.IsCohomology n X) (ht : IsProjectiveTest.{u,v,t,w} T) :
    I.HasMapCohomology T n (T.arrows X) := by
  obtain ⟨p,hp,hk,hg,hl⟩ := h
  let Z := kerModule (I.d_intertwines n)
  have hpi : Z.Intertwines X p := by
    constructor
    · intro k x
      obtain ⟨_,he⟩ := hg k x
      exact he
    · intro a x
      obtain ⟨_,he⟩ := hl a x
      exact he
  have hs : Function.Surjective (hpi.post T) := by
    intro f
    obtain ⟨g,he⟩ := ht hpi f (fun x => hp (f.val x))
    exact ⟨g,Subtype.ext he⟩
  obtain ⟨s,hs'⟩ := (hpi.post T).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have hsx (x : T.arrows X) : p.comp (s x).val = x.val := congrArg Subtype.val (LinearMap.congr_fun hs' x)
  let j := kerModule_inclusion (I.d_intertwines n)
  let r := (j.post T).comp s
  refine ⟨r,fun x => LinearMap.ext fun y => LinearMap.mem_ker.mp ((s x).val y).property,?_⟩
  intro f hf
  let a := cycleArrow f hf
  have hb (x : T.arrows X) : I.MapBoundary T n (f - r x) ↔ hpi.post T a = x := by
    rw [mapBoundary_iff]
    have heq (g : T.arrows (I.term (n-1))) :
        ((LinearMap.ker (I.d n)).subtype.comp (I.toCycles n)).comp g.val = (f - r x).val ↔
        (I.toCycles n).comp g.val = (a - s x).val := by
      exact ⟨fun e => LinearMap.ext fun y => Subtype.ext (LinearMap.congr_fun e y),
        fun e => LinearMap.ext fun y => congrArg Subtype.val (LinearMap.congr_fun e y)⟩
    have hh : LinearMap.ker p = LinearMap.range (I.toCycles n) := hk.trans (I.range_toCycles n).symm
    constructor
    · rintro ⟨g,he⟩
      apply Subtype.ext
      rw [← hsx x]
      ext y
      change p (a.val y) = p ((s x).val y)
      rw [← sub_eq_zero,← map_sub]
      apply LinearMap.mem_ker.mp
      rw [hh]
      exact ⟨g.val y,LinearMap.congr_fun ((heq g).mp he) y⟩
    · intro he
      obtain ⟨g,hg'⟩ := ht (I.toCycles_intertwines n) (a - s x) (by
        intro y
        rw [← hh,LinearMap.mem_ker]
        change p (a.val y - (s x).val y) = 0
        rw [map_sub,sub_eq_zero]
        exact LinearMap.congr_fun ((congrArg Subtype.val he).trans (hsx x).symm) y)
      exact ⟨g,(heq g).mpr hg'⟩
  exact ⟨_,(hb _).mpr rfl,fun x hx => ((hb x).mp hx).symm⟩

variable {i : P.RelativePairHom Q} {A : ModuleCochainComplex.{u,v,max t w} P}
  {J : ModuleCochainComplex.{u',v',max t w} Q} {U : ModuleRep.{u',v',t} Q}

private theorem equiv_sub {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (e : U ≃ₗ[ℂ] V) (x y : U) : e (x - y) = e x - e y := map_sub e x y

theorem IsRightAdjointComplex.mapCohomology (h : A.IsRightAdjointComplex i J)
    (hi : i.IsGeometric) (hj : J.HasMapCohomology U n H) :
    A.HasMapCohomology (U.restrictAlong i hi) n H := by
  obtain ⟨c,hc,hd⟩ := h
  let e (m : ℕ) := (hc m).arrowEquiv U
  have eq (m : ℕ) (f : U.arrows (J.term m)) :
      (A.d_intertwines m).post _ (e m f) = e (m+1) ((J.d_intertwines m).post U f) := by
    apply Subtype.ext
    change (A.d m).comp ((c m).comp f.val) = (c (m+1)).comp ((J.d m).comp f.val)
    rw [← LinearMap.comp_assoc,← LinearMap.comp_assoc,hd]
  have hz (m : ℕ) (f : U.arrows (J.term m)) :
      (A.d m).comp (e m f).val = 0 ↔ (J.d m).comp f.val = 0 := by
    have hh : (A.d_intertwines m).post _ (e m f) = 0 ↔ (J.d_intertwines m).post U f = 0 := by
      rw [eq]
      exact (e (m+1)).map_eq_zero_iff
    exact ⟨fun a => congrArg Subtype.val (hh.mp (Subtype.ext a)),
      fun a => congrArg Subtype.val (hh.mpr (Subtype.ext a))⟩
  have hb (m : ℕ) (f : U.arrows (J.term m)) :
      A.MapBoundary _ m (e m f) ↔ J.MapBoundary U m f := by
    cases m with
    | zero => exact map_eq_zero_iff _ (e 0).injective
    | succ m =>
      constructor
      · rintro ⟨g,hg⟩
        obtain ⟨a,rfl⟩ := (e m).surjective g
        have he := (eq m a).symm.trans (Subtype.ext hg)
        exact ⟨a,congrArg Subtype.val ((e _).injective he)⟩
      · rintro ⟨g,hg⟩
        exact ⟨e m g,congrArg Subtype.val ((eq m g).trans (congrArg (e _) (Subtype.ext hg)))⟩
  obtain ⟨r,hr,hu⟩ := hj
  refine ⟨(e n).toLinearMap.comp r,fun x => (hz _ _).mpr (hr x),?_⟩
  intro f hf
  obtain ⟨g,rfl⟩ := (e n).surjective f
  obtain ⟨x,hx,hux⟩ := hu g ((hz _ _).mp hf)
  have he (y : H) : A.MapBoundary _ n (e n g - e n (r y)) ↔ J.MapBoundary U n (g - r y) := by
    rw [← equiv_sub (e n) g (r y),hb]
  exact ⟨x,(he x).mpr hx,fun y hy => hux y ((he y).mp hy)⟩

end ModuleCochainComplex
end Langlands.Archimedean.HarishChandraPair
