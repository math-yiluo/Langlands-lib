import Langlands.Representation.RealReductive.VoganFirstDerived
import Langlands.Representation.RealReductive.VoganTestResolution

/-! # Passing nonzero map classes to a projective resolution -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair
open ModuleRep ModuleCochainComplex
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v t w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {T U Y : ModuleRep.{u,v,t} P}
  {I : ModuleCochainComplex.{u,v,max t w} P} {C : ModuleRep.{u,v,max t w} P}

namespace ModuleCochainComplex

theorem HasNonzeroClass.shift {n : ℕ} (h : I.HasNonzeroClass T (n+1))
    (hi : I.IsInjectiveResolution C) (D : ShortPresentation Y U T)
    (hu : IsProjectiveTest.{u,v,t,max t w} U) : I.HasNonzeroClass Y n := by
  obtain ⟨a,ha,hn⟩ := h
  obtain ⟨_,_,_,_,hex⟩ := hi.2
  obtain ⟨g,hg⟩ := hu (I.d_intertwines n) (D.hp.pre _ a) (fun y => by
    rw [hex,LinearMap.mem_ker]
    exact LinearMap.congr_fun ha (D.p y))
  change (I.d n).comp g.val = a.val.comp D.p at hg
  refine ⟨D.hj.pre _ g,?_,fun hb => hn ?_⟩
  · change (I.d n).comp (g.val.comp D.j) = 0
    rw [← LinearMap.comp_assoc,hg,LinearMap.comp_assoc,D.pj,LinearMap.comp_zero]
  obtain ⟨b,hb⟩ := hi.remove_boundary D g hb
  rw [hg] at hb
  refine ⟨b,LinearMap.ext fun x => ?_⟩
  obtain ⟨y,rfl⟩ := D.surj x
  exact LinearMap.congr_fun hb y

end ModuleCochainComplex

namespace ModuleRep.TestResolution
variable (E : TestResolution T)

/-- Boundaries among maps from the indicated term of a test resolution. -/
def PreBoundary (C : ModuleRep.{u,v,w} P) : (n : ℕ) → (E.term n).arrows C → Prop
  | 0, f => f = 0
  | n+1, f => ∃ g : (E.term n).arrows C, g.val.comp (E.d n) = f.val

/-- A nonzero cohomology class in the complex of maps into `C`. -/
def HasNonzeroClassTo (C : ModuleRep.{u,v,w} P) (n : ℕ) : Prop :=
  ∃ f : (E.term n).arrows C, f.val.comp (E.d n) = 0 ∧ ¬ E.PreBoundary C n f

variable {m : ℕ} {p : (E.term m).Space →ₗ[ℂ] Y.Space}
  (hp : (E.term m).Intertwines Y p) (hs : Function.Surjective p)
  (he : LinearMap.range (E.d m) = LinearMap.ker p)
  (hi : I.IsInjectiveResolution C)
  (hproj : ∀ k, IsProjectiveTest.{u,v,t,max t w} (E.term k))

include hp hs he hi hproj in
theorem class_one (h : I.HasNonzeroClass Y 1) : E.HasNonzeroClassTo C (m+1) := by
  obtain ⟨a,ha,hn⟩ := h
  obtain ⟨i,hi',hinj,hzero,hex⟩ := hi.2
  obtain ⟨g,hg⟩ := hproj m (I.d_intertwines 0) (hp.pre _ a) (fun y => by
    rw [hex,LinearMap.mem_ker]
    exact LinearMap.congr_fun ha (p y))
  change (I.d 0).comp g.val = a.val.comp p at hg
  obtain ⟨f,hf⟩ := hproj (m+1) hi' ((E.hd m).pre _ g) (fun y => by
    rw [hzero,LinearMap.mem_ker]
    have hpy : p (E.d m y) = 0 := LinearMap.mem_ker.mp (he.le (LinearMap.mem_range_self _ _))
    exact (LinearMap.congr_fun hg (E.d m y)).trans
      ((congrArg a.val hpy).trans (map_zero _)))
  change i.comp f.val = g.val.comp (E.d m) at hf
  refine ⟨f,LinearMap.ext fun x => hinj ?_,?_⟩
  · have hh : E.d m (E.d (m+1) x) = 0 :=
      LinearMap.mem_ker.mp ((E.exact_succ m).le (LinearMap.mem_range_self _ _))
    exact (LinearMap.congr_fun hf (E.d (m+1) x)).trans
      (((congrArg g.val hh).trans (map_zero _)).trans (map_zero i).symm)
  rintro ⟨b,hb⟩
  let D := E.presentation hp hs
  let l := g - hi'.post _ b
  have hl : l.val = g.val - i.comp b.val := rfl
  have hj : l.val.comp D.j = 0 := by
    ext x
    obtain ⟨y,hy⟩ := he.ge (show (x : (E.term m).Space) ∈ LinearMap.ker p from x.property)
    change l.val (x : (E.term m).Space) = 0
    rw [← hy,hl,LinearMap.sub_apply,sub_eq_zero]
    exact (LinearMap.congr_fun hf y).symm.trans (congrArg i (LinearMap.congr_fun hb y).symm)
  obtain ⟨c,hc⟩ := D.descend l hj
  change c.val.comp p = l.val at hc
  have hz : (I.d 0).comp i = 0 := LinearMap.ext (fun x => LinearMap.mem_ker.mp
    (hzero.le (LinearMap.mem_range_self _ x)))
  have hcp : ((I.d 0).comp c.val).comp p = a.val.comp p := by
    rw [LinearMap.comp_assoc,hc,hl,LinearMap.comp_sub,← LinearMap.comp_assoc,hz,
      LinearMap.zero_comp,sub_zero,hg]
  apply hn
  refine ⟨c,LinearMap.ext fun x => ?_⟩
  obtain ⟨y,rfl⟩ := hs x
  exact LinearMap.congr_fun hcp y

include hp hs he hi hproj in
theorem class_succ {n S : ℕ} (hm : m + n = S) (h : I.HasNonzeroClass Y (n+1)) :
    E.HasNonzeroClassTo C (S+1) := by
  induction n generalizing m Y with
  | zero =>
    have : m = S := hm
    subst S
    exact E.class_one hp hs he hi hproj h
  | succ n ih =>
    obtain ⟨q,hq,hsq,heq⟩ := E.next_quotient hp he
    exact ih hq hsq heq (by omega) (h.shift hi (E.presentation hp hs) (hproj m))

include hi hproj in
theorem class_of_injective {n : ℕ} (h : I.HasNonzeroClass T n) :
    E.HasNonzeroClassTo C n := by
  cases n with
  | succ n => exact E.class_succ E.haug E.surj E.exact_zero hi hproj (Nat.zero_add _) h
  | zero =>
    obtain ⟨a,ha,hn⟩ := h
    obtain ⟨i,hi',hinj,hzero,_⟩ := hi.2
    obtain ⟨f,hf⟩ := hproj 0 hi' (E.haug.pre _ a) (fun x => by
      rw [hzero,LinearMap.mem_ker]
      exact LinearMap.congr_fun ha (E.aug x))
    change i.comp f.val = a.val.comp E.aug at hf
    refine ⟨f,LinearMap.ext fun x => hinj ?_,?_⟩
    · have hx : E.aug (E.d 0 x) = 0 := LinearMap.mem_ker.mp
        (E.exact_zero.le (LinearMap.mem_range_self _ x))
      exact (LinearMap.congr_fun hf (E.d 0 x)).trans
        (((congrArg a.val hx).trans (map_zero _)).trans (map_zero i).symm)
    intro hz
    change f = 0 at hz
    apply hn
    change a = 0
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := E.surj x
    rw [hz] at hf
    exact (LinearMap.congr_fun hf y).symm.trans (map_zero i)

end ModuleRep.TestResolution
end Langlands.Archimedean.HarishChandraPair
