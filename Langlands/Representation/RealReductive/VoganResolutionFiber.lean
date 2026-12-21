import Langlands.Representation.RealReductive.Vogan.CochainComparison
import Langlands.Representation.Archimedean.GKModuleProduct

/-! # Resolving a kernel by the shifted cone of a comparison -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}

namespace ModuleRep

/-- Binary product with coordinatewise pair actions. -/
abbrev binary (X Y : ModuleRep.{u,v,w} P) : ModuleRep.{u,v,w} P where
  Space := X.Space × Y.Space
  groupAction := X.groupAction.prod Y.groupAction
  lieAction := gkProductLie X.lieAction Y.lieAction
  isGKModule := IsGKModule.prod _ _ P X.isGKModule Y.isGKModule

theorem IsInjective.binary {X Y : ModuleRep.{u,v,w} P} (hx : X.IsInjective)
    (hy : Y.IsInjective) : (X.binary Y).IsInjective := by
  intro A B j f hj hi hf
  obtain ⟨a,ha,ea⟩ := hx A B j ((LinearMap.fst ℂ X.Space Y.Space).comp f) hj hi
    ⟨fun k x => congrArg Prod.fst (hf.1 k x),fun z x => congrArg Prod.fst (hf.2 z x)⟩
  obtain ⟨b,hb,eb⟩ := hy A B j ((LinearMap.snd ℂ X.Space Y.Space).comp f) hj hi
    ⟨fun k x => congrArg Prod.snd (hf.1 k x),fun z x => congrArg Prod.snd (hf.2 z x)⟩
  exact ⟨a.prod b,⟨fun k x => Prod.ext (ha.1 k x) (hb.1 k x),
    fun z x => Prod.ext (ha.2 z x) (hb.2 z x)⟩,
    LinearMap.ext fun x => Prod.ext (DFunLike.congr_fun ea x) (DFunLike.congr_fun eb x)⟩

end ModuleRep

namespace ModuleCochainComplex.Comparison
variable {I J : ModuleCochainComplex.{u,v,w} P} (f : Comparison I J)

abbrev fiberTerm : ℕ → ModuleRep.{u,v,w} P
  | 0 => I.term 0
  | n+1 => (I.term (n+1)).binary (J.term n)

def fiberD : ∀ n, (fiberTerm (I := I) (J := J) n).Space →ₗ[ℂ]
    (fiberTerm (I := I) (J := J) (n+1)).Space
  | 0 => (-I.d 0).prod (f.app 0)
  | n+1 => ((-I.d (n+1)).comp (LinearMap.fst ℂ _ _)).prod
      ((f.app (n+1)).coprod (J.d n))

theorem fiberD_intertwines (n : ℕ) :
    (fiberTerm (I := I) (J := J) n).Intertwines (fiberTerm (I := I) (J := J) (n+1))
      (f.fiberD n) := by
  cases n with
  | zero =>
    constructor
    · intro k x
      exact Prod.ext (by change -I.d 0 ((I.term 0).groupAction k x) = (I.term 1).groupAction k (-I.d 0 x); rw [map_neg,(I.d_intertwines 0).1]; rfl)
        ((f.int 0).1 k x)
    · intro z x
      exact Prod.ext (by change -I.d 0 ((I.term 0).lieAction z x) = (I.term 1).lieAction z (-I.d 0 x); rw [map_neg,(I.d_intertwines 0).2]; rfl)
        ((f.int 0).2 z x)
  | succ n =>
    constructor
    · rintro k ⟨x,y⟩
      exact Prod.ext (by change -I.d (n+1) ((I.term (n+1)).groupAction k x) = (I.term (n+2)).groupAction k (-I.d (n+1) x)
                         rw [map_neg,(I.d_intertwines (n+1)).1]; rfl)
        (by change f.app (n+1) ((I.term (n+1)).groupAction k x) + J.d n ((J.term n).groupAction k y) = (J.term (n+1)).groupAction k (f.app (n+1) x + J.d n y)
            rw [map_add,(f.int (n+1)).1,(J.d_intertwines n).1]; rfl)
    · rintro z ⟨x,y⟩
      exact Prod.ext (by change -I.d (n+1) ((I.term (n+1)).lieAction z x) = (I.term (n+2)).lieAction z (-I.d (n+1) x)
                         rw [map_neg,(I.d_intertwines (n+1)).2]; rfl)
        (by change f.app (n+1) ((I.term (n+1)).lieAction z x) + J.d n ((J.term n).lieAction z y) = (J.term (n+1)).lieAction z (f.app (n+1) x + J.d n y)
            rw [map_add,(f.int (n+1)).2,(J.d_intertwines n).2]; rfl)

theorem fiberD_sq (n : ℕ) : (f.fiberD (n+1)).comp (f.fiberD n) = 0 := by
  have sq (C : ModuleCochainComplex.{u,v,w} P) (m : ℕ) (x : (C.term m).Space) :
      C.d (m+1) (C.d m x) = 0 := DFunLike.congr_fun (C.d_comp_d m) x
  have comm (m : ℕ) (x : (I.term m).Space) :
      f.app (m+1) (I.d m x) = J.d m (f.app m x) := DFunLike.congr_fun (f.comm m) x
  apply LinearMap.ext
  cases n with
  | zero =>
    intro x
    change (-I.d 1 (-I.d 0 x),f.app 1 (-I.d 0 x) + J.d 0 (f.app 0 x)) = (0,0)
    simp only [map_neg,sq I 0,comm 0,neg_zero,neg_add_cancel]
  | succ n =>
    rintro ⟨x,y⟩
    change (-I.d (n+2) (-I.d (n+1) x),f.app (n+2) (-I.d (n+1) x) +
      J.d (n+1) (f.app (n+1) x + J.d n y)) = (0,0)
    simp only [map_neg,map_add,sq,comm,neg_zero,add_zero,neg_add_cancel]

/-- The homotopy fiber, with differential $(-d_I,f+d_J)$ in block notation. -/
abbrev fiber : ModuleCochainComplex.{u,v,w} P where
  term := fiberTerm (I := I) (J := J)
  d := f.fiberD
  d_intertwines := f.fiberD_intertwines
  d_comp_d := f.fiberD_sq

variable {A B C : ModuleRep.{u,v,w} P} {a : A.Space →ₗ[ℂ] B.Space}
  {b : B.Space →ₗ[ℂ] C.Space} {i : B.Space →ₗ[ℂ] (I.term 0).Space}
  {j : C.Space →ₗ[ℂ] (J.term 0).Space}

theorem fiber_exact_zero (hab : LinearMap.range a = LinearMap.ker b)
    (ei : LinearMap.range i = LinearMap.ker (I.d 0)) (hj : Function.Injective j)
    (e : (f.app 0).comp i = j.comp b) :
    LinearMap.range (i.comp a) = LinearMap.ker (f.fiberD 0) := by
  have comm (x : B.Space) : f.app 0 (i x) = j (b x) := DFunLike.congr_fun e x
  have di (x : B.Space) : I.d 0 (i x) = 0 := LinearMap.mem_ker.mp
    (ei ▸ (LinearMap.mem_range_self i x) : i x ∈ LinearMap.ker (I.d 0))
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    have h : b (a x) = 0 := LinearMap.mem_ker.mp (hab ▸ LinearMap.mem_range_self a x)
    change (-I.d 0 (i (a x)),f.app 0 (i (a x))) = (0,0)
    rw [di,neg_zero,comm,h,map_zero]
  · intro x hx
    change (-I.d 0 x,f.app 0 x) = (0,0) at hx
    have h : x ∈ LinearMap.range i := by
      rw [ei,LinearMap.mem_ker]
      exact neg_eq_zero.mp (congrArg Prod.fst hx)
    obtain ⟨y,rfl⟩ := h
    have hy : y ∈ LinearMap.range a := by
      rw [hab,LinearMap.mem_ker]
      apply hj
      rw [map_zero,← comm]
      exact congrArg Prod.snd hx
    obtain ⟨z,rfl⟩ := hy
    exact ⟨z,rfl⟩

theorem fiber_exact_succ (hb : Function.Surjective b)
    (ej : LinearMap.range j = LinearMap.ker (J.d 0)) (e : (f.app 0).comp i = j.comp b)
    (ei : LinearMap.range i = LinearMap.ker (I.d 0))
    (hI : ∀ n, LinearMap.range (I.d n) = LinearMap.ker (I.d (n+1)))
    (hJ : ∀ n, LinearMap.range (J.d n) = LinearMap.ker (J.d (n+1))) (n : ℕ) :
    LinearMap.range (f.fiberD n) = LinearMap.ker (f.fiberD (n+1)) := by
  refine le_antisymm (LinearMap.range_le_ker_iff.mpr (f.fiberD_sq n)) ?_
  rintro ⟨x,y⟩ h
  change (-I.d (n+1) x,f.app (n+1) x + J.d n y) = (0,0) at h
  have hx : -x ∈ LinearMap.range (I.d n) := by
    rw [hI,LinearMap.mem_ker,map_neg]
    exact congrArg Prod.fst h
  obtain ⟨t,ht⟩ := hx
  have hy : y - f.app n t ∈ LinearMap.ker (J.d n) := by
    have hcomm : J.d n (f.app n t) = f.app (n+1) (I.d n t) :=
      (DFunLike.congr_fun (f.comm n) t).symm
    rw [LinearMap.mem_ker,map_sub,hcomm,ht,map_neg,sub_neg_eq_add,add_comm (J.d n y)]
    exact congrArg Prod.snd h
  cases n with
  | zero =>
    rw [← ej] at hy
    obtain ⟨z,hz⟩ := hy
    obtain ⟨u,rfl⟩ := hb z
    have hu : I.d 0 (i u) = 0 := LinearMap.mem_ker.mp (ei ▸ LinearMap.mem_range_self i u)
    have he : f.app 0 (i u) = j (b u) := DFunLike.congr_fun e u
    refine ⟨t + i u,?_⟩
    change (-I.d 0 (t + i u),f.app 0 (t + i u)) = (x,y)
    rw [map_add,ht,hu,add_zero,neg_neg,map_add,he,hz,add_sub_cancel]
  | succ n =>
    rw [← hJ n] at hy
    obtain ⟨u,hu⟩ := hy
    refine ⟨(t,u),?_⟩
    change (-I.d (n+1) t,f.app (n+1) t + J.d n u) = (x,y)
    rw [ht,neg_neg,hu,add_sub_cancel]

theorem fiber_resolution (ha : A.Intertwines B a) (hai : Function.Injective a)
    (hb : Function.Surjective b) (hab : LinearMap.range a = LinearMap.ker b)
    (hI : I.IsInjectiveResolution B) (hJ : J.IsInjectiveResolution C)
    (hi : B.Intertwines (I.term 0) i) (hii : Function.Injective i)
    (ei : LinearMap.range i = LinearMap.ker (I.d 0)) (hj : Function.Injective j)
    (ej : LinearMap.range j = LinearMap.ker (J.d 0)) (e : (f.app 0).comp i = j.comp b) :
    f.fiber.IsInjectiveResolution A := by
  obtain ⟨hI,_,_,_,_,exI⟩ := hI
  obtain ⟨hJ,_,_,_,_,exJ⟩ := hJ
  refine ⟨?_,i.comp a,hi.comp ha,hii.comp hai,f.fiber_exact_zero hab ei hj e,
    f.fiber_exact_succ hb ej e ei exI exJ⟩
  rintro (_|n)
  · exact hI 0
  · exact (hI (n+1)).binary (hJ n)

end ModuleCochainComplex.Comparison
end Langlands.Archimedean.HarishChandraPair
