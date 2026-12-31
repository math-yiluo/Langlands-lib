import Langlands.Representation.RealReductive.VoganMapCohomology

/-! # Detecting classes on cycles by endomorphisms of a chain complex -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair
open ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}

/-- A nonnegative chain complex of modules of a pair. -/
structure ModuleChainComplex (P : HarishChandraPair K L) where
  term : ℕ → ModuleRep.{u,v,w} P
  d : (m : ℕ) → (term (m+1)).Space →ₗ[ℂ] (term m).Space
  hd : ∀ m, (term (m+1)).Intertwines (term m) (d m)
  dd : ∀ m, (d m).comp (d (m+1)) = 0

namespace ModuleChainComplex
variable (E : ModuleChainComplex.{u,v,w} P)

def cycles : (n : ℕ) → Submodule ℂ (E.term n).Space
  | 0 => ⊤
  | m+1 => LinearMap.ker (E.d m)

def PreBoundary (C : ModuleRep.{u,v,z} P) : (n : ℕ) → (E.term n).arrows C → Prop
  | 0, f => f = 0
  | m+1, f => ∃ g : (E.term m).arrows C, g.val.comp (E.d m) = f.val

/-- A family of pair endomorphisms commuting with the boundary maps. -/
structure ChainEnd where
  op : (m : ℕ) → (E.term m).arrows (E.term m)
  comm : ∀ m, (E.d m).comp (op (m+1)).val = (op m).val.comp (E.d m)

namespace ChainEnd
variable {E}

def identity (E : ModuleChainComplex.{u,v,w} P) : E.ChainEnd where
  op _ := ⟨LinearMap.id,fun _ _ => rfl,fun _ _ => rfl⟩
  comm _ := rfl

def comp (b a : E.ChainEnd) : E.ChainEnd where
  op m := (arrows.intertwines (b.op m)).post _ (a.op m)
  comm m := by
    change (E.d m).comp ((b.op (m+1)).val.comp (a.op (m+1)).val) =
      ((b.op m).val.comp (a.op m).val).comp (E.d m)
    rw [← LinearMap.comp_assoc,b.comm,LinearMap.comp_assoc,a.comm,LinearMap.comp_assoc]

end ChainEnd

variable {E} {C : ModuleRep.{u,v,z} P} {n : ℕ}

theorem PreBoundary.comp_d {f : (E.term n).arrows C} (hb : E.PreBoundary C n f) :
    f.val.comp (E.d n) = 0 := by
  cases n with
  | zero => change f = 0 at hb; rw [hb]; rfl
  | succ n =>
    obtain ⟨g,hg⟩ := hb
    rw [← hg,LinearMap.comp_assoc,E.dd,LinearMap.comp_zero]

theorem PreBoundary.post {g : (E.term n).arrows (E.term n)}
    (hb : E.PreBoundary (E.term n) n g) (f : (E.term n).arrows C) :
    E.PreBoundary C n ((arrows.intertwines f).post _ g) := by
  cases n with
  | zero => change g = 0 at hb; rw [hb,map_zero]; rfl
  | succ n =>
    obtain ⟨b,hb⟩ := hb
    refine ⟨(arrows.intertwines f).post _ b,?_⟩
    change (f.val.comp b.val).comp (E.d n) = f.val.comp g.val
    rw [LinearMap.comp_assoc,hb]

/-- Lifting is needed only against the differentials, from the term just below. -/
def LiftsDifferentials (E : ModuleChainComplex.{u,v,w} P) : Prop :=
  ∀ m (t : (E.term m).arrows (E.term m)), (∀ x, t.val x ∈ LinearMap.range (E.d m)) →
    ∃ g : (E.term m).arrows (E.term (m+1)), (E.d m).comp g.val = t.val

theorem liftsDifferentials_of_projective
    (hp : ∀ m, IsProjectiveTest.{u,v,w,w} (E.term m)) : E.LiftsDifferentials :=
  fun m => hp m (E.hd m)

variable (f : (E.term n).arrows C) (hp : E.LiftsDifferentials)
  (hz : ∀ m < n, ∃ z : E.ChainEnd, f.val.comp (z.op n).val = f.val ∧
    ∀ x ∈ E.cycles m, (z.op m).val x ∈ LinearMap.range (E.d m))

include hp hz in
theorem partial_homotopy (m : ℕ) (hm : m ≤ n) :
    ∃ a : E.ChainEnd, f.val.comp (a.op n).val = f.val ∧
      ∃ b : (E.term m).arrows (E.term m), E.PreBoundary (E.term m) m b ∧
        ∀ x, (a.op m - b).val x ∈ E.cycles m := by
  induction m with
  | zero => exact ⟨ChainEnd.identity E,rfl,0,rfl,fun _ => Submodule.mem_top⟩
  | succ m ih =>
    obtain ⟨a,ha,b,hb,hc⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨z,hf,he⟩ := hz m hm
    obtain ⟨g,hg⟩ := hp m ((arrows.intertwines (z.op m)).post _ (a.op m - b))
      (fun x => he _ (hc x))
    change (E.d m).comp g.val = (z.op m).val.comp ((a.op m).val - b.val) at hg
    refine ⟨z.comp a,?_,(E.hd m).pre _ g,⟨g,rfl⟩,?_⟩
    · change f.val.comp ((z.op n).val.comp (a.op n).val) = _
      rw [← LinearMap.comp_assoc,hf,ha]
    · intro x
      change E.d m (((z.comp a).op (m+1)).val x - g.val (E.d m x)) = 0
      have hb' : b.val (E.d m x) = 0 := LinearMap.congr_fun hb.comp_d x
      rw [map_sub,sub_eq_zero]
      refine (LinearMap.congr_fun ((z.comp a).comm m) x).trans ?_
      change (z.op m).val ((a.op m).val (E.d m x)) = E.d m (g.val (E.d m x))
      exact (congrArg (z.op m).val (by rw [LinearMap.sub_apply,hb',sub_zero] :
        (a.op m).val (E.d m x) = ((a.op m).val - b.val) (E.d m x))).trans
        (LinearMap.congr_fun hg (E.d m x)).symm

include hp hz in
theorem exists_cycle_of_not_boundary (hn : ¬ E.PreBoundary C n f) :
    ∃ x ∈ E.cycles n, f.val x ≠ 0 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,hc⟩ := partial_homotopy f hp hz n le_rfl
  have he : (arrows.intertwines f).post _ b = f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have hh : f.val ((a.op n).val x - b.val x) = 0 := h _ (hc x)
    rw [map_sub,sub_eq_zero] at hh
    exact hh.symm.trans (LinearMap.congr_fun ha x)
  exact hn (he ▸ hb.post f)

end ModuleChainComplex
end Langlands.Archimedean.HarishChandraPair
