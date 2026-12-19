import Langlands.Representation.RealReductive.VoganMapCohomology

/-! # Dimension shifting for spaces of maps of pair modules -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair
open ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v t w z
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {Y U T : ModuleRep.{u,v,t} P} {H : Type z} [AddCommGroup H] [Module ℂ H]

/-- A short exact sequence of test modules. -/
structure ModuleRep.ShortPresentation (Y U T : ModuleRep.{u,v,t} P) where
  j : Y.Space →ₗ[ℂ] U.Space
  p : U.Space →ₗ[ℂ] T.Space
  hj : Y.Intertwines U j
  hp : U.Intertwines T p
  inj : Function.Injective j
  surj : Function.Surjective p
  exactness : LinearMap.range j = LinearMap.ker p

namespace ModuleRep.ShortPresentation
variable (D : ShortPresentation Y U T)

theorem pj : D.p.comp D.j = 0 :=
  LinearMap.ext fun x => show D.p (D.j x) = 0 from LinearMap.mem_ker.mp (by
    rw [← D.exactness]
    exact LinearMap.mem_range_self D.j x)

theorem descend {X : ModuleRep.{u,v,w} P} (f : U.arrows X) (hf : f.val.comp D.j = 0) :
    ∃ g : T.arrows X, g.val.comp D.p = f.val := by
  obtain ⟨s,hs⟩ := D.p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr D.surj)
  let g := f.val.comp s
  have he (x : U.Space) : g (D.p x) = f.val x := by
    have hx : s (D.p x) - x ∈ LinearMap.ker D.p := by
      rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
      exact LinearMap.congr_fun hs (D.p x)
    rw [← D.exactness] at hx
    obtain ⟨y,hy⟩ := hx
    change f.val (s (D.p x)) = _
    rw [← sub_eq_zero,← map_sub,← hy]
    exact LinearMap.congr_fun hf y
  refine ⟨⟨g,?_,?_⟩,LinearMap.ext he⟩
  · intro k y
    obtain ⟨x,rfl⟩ := D.surj y
    have e : D.p (U.groupAction k x) = T.groupAction k (D.p x) := D.hp.1 k x
    rw [← e,he,he,(arrows.intertwines f).1]
  · intro a y
    obtain ⟨x,rfl⟩ := D.surj y
    have e : D.p (U.lieAction a x) = T.lieAction a (D.p x) := D.hp.2 a x
    rw [← e,he,he,(arrows.intertwines f).2]

end ModuleRep.ShortPresentation

namespace ModuleCochainComplex
variable {I : ModuleCochainComplex.{u,v,max t w} P} {C : ModuleRep.{u,v,max t w} P}
  {n : ℕ} (hi : I.IsInjectiveResolution C) (D : ShortPresentation Y U T)
  (hu : IsProjectiveTest.{u,v,t,max t w} U)

include hi hu in
theorem IsInjectiveResolution.projective_boundary (h0 : n = 0 → ∀ f : U.arrows C, f = 0)
    (f : U.arrows (I.term n)) (hf : (I.d n).comp f.val = 0) : I.MapBoundary U n f := by
  obtain ⟨i,hi',_,he,hex⟩ := hi.2
  cases n with
  | zero =>
    obtain ⟨g,hg⟩ := hu hi' f (fun x => by
      rw [he,LinearMap.mem_ker]
      exact LinearMap.congr_fun hf x)
    rw [h0 rfl g] at hg
    exact Subtype.ext (hg.symm.trans (LinearMap.comp_zero _))
  | succ n =>
    exact hu (I.d_intertwines n) f (fun x => by
      rw [hex,LinearMap.mem_ker]
      exact LinearMap.congr_fun hf x)

include hi D in
theorem IsInjectiveResolution.extend_cycle (f : Y.arrows (I.term n))
    (hf : (I.d n).comp f.val = 0) :
    ∃ (g : U.arrows (I.term n)) (a : T.arrows (I.term (n+1))),
      g.val.comp D.j = f.val ∧ (I.d n).comp g.val = a.val.comp D.p ∧
      (I.d (n+1)).comp a.val = 0 := by
  obtain ⟨g,hg,he⟩ := (hi.1 n).extendSmall D.hj D.inj (arrows.intertwines f)
  obtain ⟨a,ha⟩ := D.descend ⟨(I.d n).comp g,(I.d_intertwines n).comp_map hg⟩ (by
    change ((I.d n).comp g).comp D.j = 0
    rw [LinearMap.comp_assoc,he,hf])
  refine ⟨⟨g,hg⟩,a,he,ha.symm,?_⟩
  change a.val.comp D.p = (I.d n).comp g at ha
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := D.surj x
  have e : (I.d (n+1)).comp (a.val.comp D.p) = 0 := by
    rw [ha,← LinearMap.comp_assoc,I.d_comp_d,LinearMap.zero_comp]
  exact LinearMap.congr_fun e y

include hi D in
theorem IsInjectiveResolution.remove_boundary (g : U.arrows (I.term n))
    (hg : I.MapBoundary Y n (D.hj.pre _ g)) :
    ∃ b : T.arrows (I.term n), ((I.d n).comp b.val).comp D.p = (I.d n).comp g.val := by
  cases n with
  | zero =>
    change D.hj.pre _ g = 0 at hg
    obtain ⟨b,hb⟩ := D.descend g (congrArg Subtype.val hg)
    exact ⟨b,by rw [LinearMap.comp_assoc,hb]⟩
  | succ n =>
    obtain ⟨c,hc⟩ := hg
    obtain ⟨e,he,hec⟩ := (hi.1 n).extendSmall D.hj D.inj (arrows.intertwines c)
    let l : U.arrows (I.term (n+1)) := ⟨(I.d n).comp e,(I.d_intertwines n).comp_map he⟩
    obtain ⟨b,hb⟩ := D.descend (g - l) (by
      change (g.val - (I.d n).comp e).comp D.j = 0
      rw [LinearMap.sub_comp,LinearMap.comp_assoc,hec,sub_eq_zero]
      exact hc.symm)
    refine ⟨b,?_⟩
    change b.val.comp D.p = g.val - (I.d n).comp e at hb
    rw [LinearMap.comp_assoc,hb,LinearMap.comp_sub,← LinearMap.comp_assoc,I.d_comp_d,
      LinearMap.zero_comp,sub_zero]

include hi D hu in
theorem IsInjectiveResolution.boundary_shift (h0 : n = 0 → ∀ f : U.arrows C, f = 0)
    (g : U.arrows (I.term n)) (a : T.arrows (I.term (n+1)))
    (hga : (I.d n).comp g.val = a.val.comp D.p) :
    I.MapBoundary Y n (D.hj.pre _ g) ↔ I.MapBoundary T (n+1) a := by
  constructor
  · intro hg
    obtain ⟨b,hb⟩ := hi.remove_boundary D g hg
    rw [hga] at hb
    refine ⟨b,LinearMap.ext fun x => ?_⟩
    obtain ⟨y,rfl⟩ := D.surj x
    exact LinearMap.congr_fun hb y
  · rintro ⟨b,hb⟩
    let u := g - D.hp.pre _ b
    have huv : u.val = g.val - b.val.comp D.p := rfl
    have huj : u.val.comp D.j = g.val.comp D.j := by
      rw [huv,LinearMap.sub_comp,LinearMap.comp_assoc,D.pj,LinearMap.comp_zero,sub_zero]
    have h := hi.projective_boundary hu h0 u (by
      rw [huv,LinearMap.comp_sub,← LinearMap.comp_assoc,hb,hga,sub_self])
    rw [mapBoundary_iff] at h ⊢
    obtain ⟨e,he⟩ := h
    refine ⟨D.hj.pre _ e,?_⟩
    exact (LinearMap.comp_assoc D.j e.val ((LinearMap.ker (I.d n)).subtype.comp (I.toCycles n))).symm.trans ((congrArg (fun z => z.comp D.j) he).trans huj)

include hi D hu in
/-- Shift a family of cohomology representatives along a short exact sequence.
At the last step the maps from the middle test to the coefficient must vanish. -/
theorem IsInjectiveResolution.map_shift (h0 : n = 0 → ∀ f : U.arrows C, f = 0)
    (ht : I.HasMapCohomology T (n+1) H) : I.HasMapCohomology Y n H := by
  obtain ⟨r,hr,hr'⟩ := ht
  obtain ⟨_,_,_,_,hex⟩ := hi.2
  have hl (x : H) : ((D.hp.pre _).comp r) x ∈ LinearMap.range ((I.d_intertwines n).post U) := by
    obtain ⟨a,ha⟩ := hu (I.d_intertwines n) (D.hp.pre _ (r x)) (fun y => by
      rw [hex,LinearMap.mem_ker]
      exact LinearMap.congr_fun (hr x) (D.p y))
    exact ⟨a,Subtype.ext ha⟩
  obtain ⟨s,hs⟩ := lift_linear_family _ _ hl
  have hse (x : H) : (I.d n).comp (s x).val = (r x).val.comp D.p := congrArg Subtype.val (hs x)
  let u := (D.hj.pre _).comp s
  have hue (x : H) : (u x).val = (s x).val.comp D.j := rfl
  refine ⟨u,fun x => ?_,?_⟩
  · rw [hue,← LinearMap.comp_assoc,hse,LinearMap.comp_assoc,D.pj,LinearMap.comp_zero]
  intro f hf
  obtain ⟨g,a,hg,hga,ha⟩ := hi.extend_cycle D f hf
  have iff (x : H) : I.MapBoundary Y n (f - u x) ↔ I.MapBoundary T (n+1) (a - r x) := by
    have he : f - u x = D.hj.pre _ (g - s x) := by
      apply Subtype.ext
      change f.val - (s x).val.comp D.j = (g.val - (s x).val).comp D.j
      rw [LinearMap.sub_comp,hg]
    rw [he]
    apply hi.boundary_shift D hu h0
    change (I.d n).comp (g.val - (s x).val) = (a.val - (r x).val).comp D.p
    rw [LinearMap.comp_sub,LinearMap.sub_comp,hga,hse]
  obtain ⟨x,hx,hux⟩ := hr' a ha
  exact ⟨x,(iff x).mpr hx,fun y hy => hux y ((iff y).mp hy)⟩

end ModuleCochainComplex
end Langlands.Archimedean.HarishChandraPair
