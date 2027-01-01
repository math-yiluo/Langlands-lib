import Langlands.Representation.RealReductive.VoganCoinvariantComplex
import Langlands.Representation.RealReductive.VoganParabolicResolution

/-! # Null homotopies before restriction and passage to coinvariants -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair.ModuleRep.TestResolution
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w u' v'
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {T : ModuleRep.{u,v,w} P} (E : TestResolution T)

/-- A decomposition into the two terms of the chain homotopy formula at degree `n`.
The term factoring through the outgoing differential is zero at degree zero. -/
def NullAt (n : ℕ) (f : Module.End ℂ (E.term n).Space) : Prop :=
  ∃ (s : (E.term n).arrows (E.term (n+1))) (b : (E.term n).arrows (E.term n)),
    E.PreBoundary (E.term n) n b ∧ (E.d n).comp s.val = f - b.val

theorem preBoundary_d {n : ℕ} {b : (E.term n).arrows (E.term n)}
    (hb : E.PreBoundary (E.term n) n b) (x : (E.term (n+1)).Space) :
    b.val (E.d n x) = 0 := by
  cases n with
  | zero => change b = 0 at hb; rw [hb]; rfl
  | succ n =>
    obtain ⟨g,hg⟩ := hb
    rw [← hg,LinearMap.comp_apply,LinearMap.mem_ker.mp
      ((E.exact_succ n).le (LinearMap.mem_range_self _ x)),map_zero]

/-- A chain endomorphism inducing zero at the augmentation is null in every degree. -/
theorem nullAt_of_aug (hp : ∀ n, IsProjectiveTest.{u,v,w,w} (E.term n))
    (f : ∀ n, (E.term n).arrows (E.term n))
    (ha : ∀ x, E.aug ((f 0).val x) = 0)
    (hd : ∀ n x, E.d n ((f (n+1)).val x) = (f n).val (E.d n x))
    (n : ℕ) : E.NullAt n (f n).val := by
  induction n with
  | zero =>
    obtain ⟨s,hs⟩ := hp 0 (E.hd 0) (f 0) fun x =>
      E.exact_zero.ge (LinearMap.mem_ker.mpr (ha x))
    refine ⟨s,0,rfl,?_⟩
    change (E.d 0).comp s.val = (f 0).val - 0
    rw [hs,sub_zero]
  | succ n ih =>
    obtain ⟨s,b,hb,hs⟩ := ih
    let c := (E.hd n).pre _ s
    have hc (x : (E.term (n+1)).Space) :
        (f (n+1) - c).val x ∈ LinearMap.range (E.d (n+1)) := by
      rw [E.exact_succ,LinearMap.mem_ker]
      change E.d n ((f (n+1)).val x - s.val (E.d n x)) = 0
      rw [map_sub,hd,← LinearMap.comp_apply (E.d n) s.val,hs,LinearMap.sub_apply,E.preBoundary_d hb,sub_zero,
        sub_self]
    obtain ⟨t,ht⟩ := hp (n+1) (E.hd (n+1)) _ hc
    exact ⟨t,c,⟨s,rfl⟩,ht⟩

variable {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {P' : HarishChandraPair K' L'}
  (i : P'.RelativePairHom P) (hi : i.IsGeometric) (U : StableIdeal P')
local notation "D" => E.restrictAlong i hi
local notation "C" => coinvariantComplex (D) U

/-- A null homotopy only in the larger category suffices to kill homology
of the restricted complex after taking coinvariants. -/
theorem coinvariant_boundary_of_nullAt {n : ℕ} {f : Module.End ℂ (E.term n).Space}
    (h : E.NullAt n f) (x : (E.term n).Space)
    (hx : U.projection ((D).term n) x ∈ (C).cycles n) :
    U.projection ((D).term n) (f x) ∈ LinearMap.range ((C).d n) := by
  obtain ⟨s,b,hb,hs⟩ := h
  have hzero : U.projection ((D).term n) (b.val x) = 0 := by
    cases n with
    | zero => change b = 0 at hb; rw [hb]; exact map_zero _
    | succ n =>
      obtain ⟨g,hg⟩ := hb
      have hg' : ((D).term n).Intertwines ((D).term (n+1)) g.val :=
        ⟨fun k => (arrows.intertwines g).1 (i.groupHom k),
          fun a => (arrows.intertwines g).2 (i.lieHom a)⟩
      have hdx : U.projection ((D).term n) (E.d n x) = 0 := LinearMap.mem_ker.mp hx
      rw [← hg,LinearMap.comp_apply]
      exact (U.map_projection hg' (E.d n x)).symm.trans
        ((congrArg (U.map hg').val hdx).trans (map_zero _))
  refine ⟨U.projection ((D).term (n+1)) (s.val x),?_⟩
  change U.projection ((D).term n) (E.d n (s.val x)) = _
  rw [← LinearMap.comp_apply,hs,LinearMap.sub_apply]
  refine (map_sub (U.projection ((D).term n)) (f x) (b.val x)).trans ?_
  exact sub_eq_self.mpr hzero

end Langlands.Archimedean.HarishChandraPair.ModuleRep.TestResolution
