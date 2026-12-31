import Langlands.Representation.RealReductive.VoganMapCohomology
import Langlands.Representation.RealReductive.Vogan.CochainSplitDegree
import Langlands.Representation.RealReductive.Vogan.CoinductionInStages

/-! # Testing the first nonzero derived right adjoint -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair.ModuleCochainComplex
open ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v t w z u' v'
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}
  {T : ModuleRep.{u,v,t} P} {X : ModuleRep.{u,v,z} P}
  {J : ModuleCochainComplex.{u,v,w} P} {n : ℕ}

/-- Nonvanishing in degree `n` of the cohomology of maps from a fixed test. -/
def HasNonzeroClass (J : ModuleCochainComplex.{u,v,w} P) (T : ModuleRep.{u,v,t} P) (n : ℕ) : Prop :=
  ∃ f : T.arrows (J.term n), (J.d n).comp f.val = 0 ∧ ¬ J.MapBoundary T n f

theorem IsCohomology.hasNonzeroClass_zero (h : J.IsCohomology 0 X)
    (f : T.arrows X) (hf : f ≠ 0) : J.HasNonzeroClass T 0 := by
  obtain ⟨p,hp,hk,hg,hl⟩ := h
  have hinj : Function.Injective p := by
    apply LinearMap.ker_eq_bot.mp
    rw [hk]
    ext x
    change (x : (J.term 0).Space) = 0 ↔ x = 0
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  let e := LinearEquiv.ofBijective p ⟨hinj,hp⟩
  let g := (LinearMap.ker (J.d 0)).subtype.comp e.symm.toLinearMap
  have eg (x) : p (e.symm x) = x := e.apply_symm_apply x
  have h : X.Intertwines (J.term 0) g := by
    constructor
    · intro k x
      obtain ⟨hm,he⟩ := hg k (e.symm x)
      rw [eg] at he
      exact congrArg Subtype.val (hinj ((eg _).trans he.symm))
    · intro a x
      obtain ⟨hm,he⟩ := hl a (e.symm x)
      rw [eg] at he
      exact congrArg Subtype.val (hinj ((eg _).trans he.symm))
  refine ⟨h.post T f,LinearMap.ext fun x => (e.symm (f.val x)).property,?_⟩
  intro hz
  have hi : Function.Injective g := Subtype.val_injective.comp e.symm.injective
  apply hf
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply hi
  exact (LinearMap.congr_fun (congrArg Subtype.val (show h.post T f = 0 from hz)) x).trans
    (map_zero g).symm

theorem SplitFirstDifferential.hasNonzeroClass (s : SplitFirstDifferential J)
    (h : s.tail.HasNonzeroClass T n) : J.HasNonzeroClass T (n+1) := by
  cases n with
  | zero =>
    obtain ⟨f,hf,hn⟩ := h
    refine ⟨(kerModule_inclusion s.intertwines).post T f,hf,?_⟩
    rintro ⟨g,hg⟩
    apply hn
    change f = 0
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have he : J.d 0 (g.val x) = (f.val x).val := LinearMap.congr_fun hg x
    have hz := s.retract_apply (g.val x)
    rw [he,LinearMap.mem_ker.mp (f.val x).property] at hz
    exact Subtype.ext (he.symm.trans ((congrArg (J.d 0) hz.symm).trans (map_zero _)))
  | succ n =>
    obtain ⟨f,hf,hn⟩ := h
    refine ⟨f,hf,?_⟩
    rintro ⟨g,hg⟩
    apply hn
    cases n with
    | zero =>
      refine ⟨s.project_intertwines.post T g,LinearMap.ext fun x => ?_⟩
      exact (s.d_one_project (g.val x)).trans (LinearMap.congr_fun hg x)
    | succ m => exact ⟨g,hg⟩

/-- A nonzero arrow into cohomology gives a nonzero map class when the
terms are injective and the complex is exact in all earlier degrees. -/
theorem IsCohomology.hasNonzeroClass (h : J.IsCohomology n X)
    (hi : ∀ m, (J.term m).IsInjective) (he : ∀ m < n, J.IsExactAt m)
    (f : T.arrows X) (hf : f ≠ 0) : J.HasNonzeroClass T n := by
  induction n generalizing J with
  | zero => exact h.hasNonzeroClass_zero f hf
  | succ n ih =>
    obtain ⟨s⟩ := exists_splitFirstDifferential (hi 0) (he 0 (Nat.succ_pos _))
    exact s.hasNonzeroClass (ih (s.tail_cohomology n h) (s.tail_injective hi)
      fun m hm => s.tail_exact m (he _ (Nat.succ_lt_succ hm)))

variable {i : P.RelativePairHom Q} {A : ModuleCochainComplex.{u,v,max t w} P}
  {B : ModuleCochainComplex.{u',v',max t w} Q} {U : ModuleRep.{u',v',t} Q}
  {Y : ModuleRep.{u',v',z} Q}

theorem IsRightAdjointComplex.hasNonzeroClass (h : A.IsRightAdjointComplex i B)
    (hi : i.IsGeometric) (hb : B.HasNonzeroClass U n) :
    A.HasNonzeroClass (U.restrictAlong i hi) n := by
  obtain ⟨c,hc,hd⟩ := h
  let e (m : ℕ) := (hc m).arrowEquiv U
  have eq (m : ℕ) (f : U.arrows (B.term m)) :
      (A.d_intertwines m).post _ (e m f) = e (m+1) ((B.d_intertwines m).post U f) := by
    apply Subtype.ext
    change (A.d m).comp ((c m).comp f.val) = (c (m+1)).comp ((B.d m).comp f.val)
    rw [← LinearMap.comp_assoc,← LinearMap.comp_assoc,hd]
  obtain ⟨f,hf,hn⟩ := hb
  have hz : (B.d_intertwines n).post U f = 0 := Subtype.ext hf
  have hz' : (A.d_intertwines n).post _ (e n f) = 0 := (eq n f).trans ((e (n+1)).map_eq_zero_iff.mpr hz)
  refine ⟨e n f,congrArg Subtype.val hz',?_⟩
  intro h
  apply hn
  cases n with
  | zero => exact (e 0).map_eq_zero_iff.mp h
  | succ m =>
    obtain ⟨g,hg⟩ := h
    obtain ⟨a,rfl⟩ := (e m).surjective g
    exact ⟨a,congrArg Subtype.val ((e _).injective ((eq m a).symm.trans (Subtype.ext hg)))⟩

theorem IsRightAdjointComplex.first_class (h : A.IsRightAdjointComplex i B)
    (hi : i.IsGeometric) (ha : ∀ m, (A.term m).IsInjective)
    (hy : B.IsCohomology n Y) (he : ∀ m < n, B.IsExactAt m)
    (f : U.arrows Y) (hf : f ≠ 0) : A.HasNonzeroClass (U.restrictAlong i hi) n := by
  apply h.hasNonzeroClass hi
  obtain ⟨c,hc,_⟩ := h
  exact hy.hasNonzeroClass (fun m => (hc m).injective (ha m)) he f hf

end Langlands.Archimedean.HarishChandraPair.ModuleCochainComplex
