import Langlands.Representation.RealReductive.VoganMapShift

/-! # Computing a derived multiplicity by a resolution of the test -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair
open ModuleRep ModuleCochainComplex
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v t w z u' v'
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {T : ModuleRep.{u,v,t} P} {H : Type z} [AddCommGroup H] [Module ℂ H]
  {I : ModuleCochainComplex.{u,v,max t w} P} {C : ModuleRep.{u,v,max t w} P}

namespace ModuleCochainComplex

theorem IsInjectiveResolution.map_zero (hi : I.IsInjectiveResolution C)
    (ht : I.HasMapCohomology T 0 H) : Nonempty (H ≃ₗ[ℂ] T.arrows C) := by
  obtain ⟨i,hi',hinj,he,_⟩ := hi.2
  obtain ⟨r,hr,hu⟩ := ht
  obtain ⟨p,hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have heq (x : H) (y : T.Space) : i (p ((r x).val y)) = (r x).val y := by
    have hy : (r x).val y ∈ LinearMap.range i := by
      rw [he,LinearMap.mem_ker]
      exact LinearMap.congr_fun (hr x) y
    obtain ⟨a,ha⟩ := hy
    rw [← ha]
    exact congrArg i (LinearMap.congr_fun hp a)
  have hf (x : H) : T.Intertwines C (p.comp (r x).val) := by
    constructor
    · intro k y
      apply hinj
      rw [hi'.1,LinearMap.comp_apply,LinearMap.comp_apply,heq,heq]
      exact (arrows.intertwines (r x)).1 k y
    · intro a y
      apply hinj
      rw [hi'.2,LinearMap.comp_apply,LinearMap.comp_apply,heq,heq]
      exact (arrows.intertwines (r x)).2 a y
  let s : H →ₗ[ℂ] T.arrows C :=
    { toFun := fun x => ⟨_,hf x⟩
      map_add' := fun x y => Subtype.ext (by
        change p.comp (r (x + y)).val = p.comp (r x).val + p.comp (r y).val
        rw [map_add]; exact LinearMap.comp_add _ _ _)
      map_smul' := fun a x => Subtype.ext (by
        change p.comp (r (a • x)).val = a • (p.comp (r x).val)
        rw [map_smul]; exact LinearMap.comp_smul _ _ _) }
  have hs (x : H) : hi'.post T (s x) = r x := Subtype.ext (LinearMap.ext (heq x))
  have ha (f : T.arrows C) : (I.d 0).comp (hi'.post T f).val = 0 := by
    apply LinearMap.ext
    intro y
    exact show I.d 0 (i (f.val y)) = 0 from LinearMap.mem_ker.mp (by
      rw [← he]; exact LinearMap.mem_range_self i _)
  have hb (f : T.arrows C) (x : H) : I.MapBoundary T 0 (hi'.post T f - r x) ↔ f = s x := by
    change hi'.post T f - r x = 0 ↔ _
    rw [sub_eq_zero,← hs]
    exact ⟨fun h => Subtype.ext (LinearMap.ext fun y => hinj (LinearMap.congr_fun
      (congrArg Subtype.val h) y)),congrArg _⟩
  refine ⟨LinearEquiv.ofBijective s ⟨?_,?_⟩⟩
  · intro x y e
    have h := hu _ (ha (s x))
    exact h.unique ((hb _ x).mpr rfl) ((hb _ y).mpr e)
  · intro f
    obtain ⟨x,hx,_⟩ := hu _ (ha f)
    exact ⟨x,((hb _ x).mp hx).symm⟩

end ModuleCochainComplex

namespace ModuleRep

/-- An exact augmented sequence of pair modules resolving a test object. -/
structure TestResolution (T : ModuleRep.{u,v,t} P) where
  term : ℕ → ModuleRep.{u,v,t} P
  d : (m : ℕ) → (term (m+1)).Space →ₗ[ℂ] (term m).Space
  hd : ∀ m, (term (m+1)).Intertwines (term m) (d m)
  aug : (term 0).Space →ₗ[ℂ] T.Space
  haug : (term 0).Intertwines T aug
  surj : Function.Surjective aug
  exact_zero : LinearMap.range (d 0) = LinearMap.ker aug
  exact_succ : ∀ m, LinearMap.range (d (m+1)) = LinearMap.ker (d m)

namespace TestResolution
variable (E : TestResolution T) {m : ℕ} {Y : ModuleRep.{u,v,t} P}
  {p : (E.term m).Space →ₗ[ℂ] Y.Space}
  (hp : (E.term m).Intertwines Y p) (hs : Function.Surjective p)
  (he : LinearMap.range (E.d m) = LinearMap.ker p)

/-- The kernel presentation at an intermediate quotient of a resolution. -/
def presentation (hp : (E.term m).Intertwines Y p) (hs : Function.Surjective p) :
    ShortPresentation (kerModule hp) (E.term m) Y where
  j := (LinearMap.ker p).subtype
  p := p
  hj := kerModule_inclusion hp
  hp := hp
  inj := Subtype.val_injective
  surj := hs
  exactness := Submodule.range_subtype _

include hp hs he in
theorem quotient_arrows (hz : ∀ f : (E.term (m+1)).arrows C, f = 0) :
    Function.Bijective (hp.pre C) := by
  constructor
  · intro f g h
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    obtain ⟨y,rfl⟩ := hs x
    exact LinearMap.congr_fun (congrArg Subtype.val h) y
  · intro f
    have h : f.val.comp (LinearMap.ker p).subtype = 0 := by
      apply LinearMap.ext
      intro x
      have hx : x.val ∈ LinearMap.range (E.d m) := he.ge x.property
      obtain ⟨y,hy⟩ := hx
      change f.val x.val = 0
      rw [← hy]
      exact LinearMap.congr_fun (congrArg Subtype.val (hz ((E.hd m).pre C f))) y
    obtain ⟨g,hg⟩ := (E.presentation hp hs).descend f h
    exact ⟨g,Subtype.ext hg⟩

include he hp in
theorem next_quotient :
    ∃ q : (E.term (m+1)).Space →ₗ[ℂ] (kerModule hp).Space,
      (E.term (m+1)).Intertwines (kerModule hp) q ∧ Function.Surjective q ∧
      LinearMap.range (E.d (m+1)) = LinearMap.ker q := by
  let q := (E.d m).codRestrict (LinearMap.ker p) (fun x => by
    rw [← he]; exact LinearMap.mem_range_self _ _)
  refine ⟨q,⟨fun k x => Subtype.ext ((E.hd m).1 k x),
    fun a x => Subtype.ext ((E.hd m).2 a x)⟩,?_,?_⟩
  · intro x
    have hx : x.val ∈ LinearMap.range (E.d m) := he.ge x.property
    obtain ⟨y,hy⟩ := hx
    exact ⟨y,Subtype.ext hy⟩
  · rw [E.exact_succ]
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

include hp hs he in
theorem iterate (hi : I.IsInjectiveResolution C)
    (hproj : ∀ k, IsProjectiveTest.{u,v,t,max t w} (E.term k))
    {n S : ℕ} (hm : m + n = S)
    (hz : ∀ k, k ≠ S → ∀ f : (E.term k).arrows C, f = 0)
    (ht : I.HasMapCohomology Y n H) : Nonempty (H ≃ₗ[ℂ] (E.term S).arrows C) := by
  induction n generalizing m Y with
  | zero =>
    have e : m = S := hm
    subst S
    obtain ⟨a⟩ := hi.map_zero ht
    exact ⟨a.trans (LinearEquiv.ofBijective _ (E.quotient_arrows hp hs he (hz _ (by omega))))⟩
  | succ n ih =>
    obtain ⟨q,hq,hsq,heq⟩ := E.next_quotient hp he
    have h := hi.map_shift (E.presentation hp hs) (hproj m) (fun _ => hz _ (by omega)) ht
    exact ih hq hsq heq (by omega) h

end TestResolution
end ModuleRep

variable {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}
  {i : P.RelativePairHom Q} {X : ModuleRep.{u',v',max t w} Q} {S : ℕ}

/-- A resolution of a restricted projective test computes the tested derived
right adjoint when maps to the coefficient are concentrated in one degree. -/
theorem IsDerivedRightAdjointValue.test_resolution (h : IsDerivedRightAdjointValue i S C X)
    (hi : i.IsGeometric) (U : ModuleRep.{u',v',t} Q) (hu : IsProjectiveTest.{u',v',t,max t w} U)
    (E : TestResolution (U.restrictAlong i hi))
    (hproj : ∀ k, IsProjectiveTest.{u,v,t,max t w} (E.term k))
    (hz : ∀ k, k ≠ S → ∀ f : (E.term k).arrows C, f = 0) :
    Nonempty (U.arrows X ≃ₗ[ℂ] (E.term S).arrows C) := by
  obtain ⟨I,J,hI,hJ,hX⟩ := h
  have ht := hJ.mapCohomology hi (hX.mapCohomology hu)
  exact E.iterate E.haug E.surj E.exact_zero hI hproj (Nat.zero_add S) hz ht

end Langlands.Archimedean.HarishChandraPair
