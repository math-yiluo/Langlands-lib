import Langlands.Representation.RealReductive.Vogan.CoinductionInStages
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Word coefficients of modules of a Harish-Chandra pair -/

noncomputable section
namespace Langlands.Archimedean.HarishChandraPair.ModuleRep
open FiniteVectors
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w t
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {E : Type w} [AddCommGroup E] [Module ℂ E]

/-- Apply group elements and Lie algebra elements in the order given. -/
def wordAction (T : ModuleRep.{u,v,t} P) : List (K ⊕ L) → Module.End ℂ T.Space
  | [] => LinearMap.id
  | .inl k :: l => (T.wordAction l).comp (T.groupAction k)
  | .inr a :: l => (T.wordAction l).comp (T.lieAction a)

/-- All coefficients obtained by first acting on a vector and then evaluating `f`. -/
def wordCoefficient (T : ModuleRep.{u,v,t} P) (f : T.Space →ₗ[ℂ] E) :
    T.Space →ₗ[ℂ] (List (K ⊕ L) → E) :=
  LinearMap.pi fun l => f.comp (T.wordAction l)

variable (F : ∀ T : ModuleRep.{u,v,t} P, (T.Space →ₗ[ℂ] E) → Prop)

/-- Coefficients for the allowed output maps, in a universe independent of
that of the family of test modules. -/
def wordSpace : Submodule ℂ (List (K ⊕ L) → E) :=
  Submodule.span ℂ {y | ∃ (T : ModuleRep.{u,v,t} P) (f : T.Space →ₗ[ℂ] E),
    F T f ∧ ∃ x, T.wordCoefficient f x = y}

namespace wordSpace

variable {T : ModuleRep.{u,v,t} P} {f : T.Space →ₗ[ℂ] E}

def lift (hf : F T f) : T.Space →ₗ[ℂ] wordSpace F :=
  (T.wordCoefficient f).codRestrict _ fun x => Submodule.subset_span ⟨T,f,hf,x,rfl⟩

@[elab_as_elim] theorem inductionOn {p : wordSpace F → Prop} (y : wordSpace F)
    (gen : ∀ (T : ModuleRep.{u,v,t} P) (f : T.Space →ₗ[ℂ] E) (hf : F T f) x, p (lift F hf x))
    (zero : p 0) (add : ∀ y z, p y → p z → p (y + z))
    (smul : ∀ (c : ℂ) y, p y → p (c • y)) : p y := by
  rcases y with ⟨y,hy⟩
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨T,f,hf,x,rfl⟩ := hy; exact gen T f hf x
  | zero => exact zero
  | add y z hy hz iy iz => exact add ⟨y,hy⟩ ⟨z,hz⟩ iy iz
  | smul c y hy iy => exact smul c ⟨y,hy⟩ iy

theorem ext_gen {B : Type*} [AddCommGroup B] [Module ℂ B]
    {a b : wordSpace F →ₗ[ℂ] B}
    (h : ∀ (T : ModuleRep.{u,v,t} P) (f : T.Space →ₗ[ℂ] E) (hf : F T f) x,
      a (lift F hf x) = b (lift F hf x)) : a = b := by
  ext1 y
  induction y using inductionOn F with
  | gen => apply h
  | zero => simp
  | add _ _ ih jh => rw [map_add,map_add,ih,jh]
  | smul _ _ ih => rw [map_smul,map_smul,ih]

/-- Prefix a letter to the argument of a coefficient. -/
def shift (a : K ⊕ L) : Module.End ℂ (wordSpace F) :=
  let d : wordSpace F →ₗ[ℂ] (List (K ⊕ L) → E) :=
    { toFun := fun y l => y.val (a :: l)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  d.codRestrict _ (by
    intro y
    induction y using inductionOn F with
    | gen T f hf x =>
      cases a with
      | inl k => exact (lift F hf (T.groupAction k x)).property
      | inr b => exact (lift F hf (T.lieAction b x)).property
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ ih jh => rw [map_add]; exact Submodule.add_mem _ ih jh
    | smul _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih)

theorem shift_group (hf : F T f) (k : K) (x : T.Space) :
    shift F (.inl k) (lift F hf x) = lift F hf (T.groupAction k x) := rfl

theorem shift_lie (hf : F T f) (a : L) (x : T.Space) :
    shift F (.inr a) (lift F hf x) = lift F hf (T.lieAction a x) := rfl

def group : Representation ℂ K (wordSpace F) where
  toFun k := shift F (.inl k)
  map_one' := by
    apply ext_gen F
    intro T f hf x
    rw [shift_group,map_one]; rfl
  map_mul' k h := by
    apply ext_gen F
    intro T f hf x
    rw [shift_group,map_mul]; rfl

def lie : L →ₗ⁅ℂ⁆ Module.End ℂ (wordSpace F) where
  toFun a := shift F (.inr a)
  map_add' a b := by
    apply ext_gen F
    intro T f hf x
    rw [shift_lie,map_add,LinearMap.add_apply,map_add]; rfl
  map_smul' c a := by
    apply ext_gen F
    intro T f hf x
    rw [shift_lie,map_smul,LinearMap.smul_apply,map_smul]; rfl
  map_lie' {a b} := by
    apply ext_gen F
    intro T f hf x
    rw [shift_lie,LieHom.map_lie,LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply,map_sub]; rfl

theorem isGKModule : P.IsGKModule (group F) (lie F) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro y
    induction y using inductionOn F with
    | gen T f hf x =>
      let g := (lift F hf).intertwiningMap_of_isIntertwiningMap T.groupAction (group F)
        (fun _ _ => rfl)
      exact IsFiniteVector.map g (T.isGKModule.1 x)
    | zero => exact isFiniteVector_zero _
    | add _ _ ih jh => exact ih.add jh
    | smul c _ ih => exact ih.smul c
  · intro y l
    induction y using inductionOn F with
    | gen T f hf x => exact T.isGKModule.2.1 x (l.comp (lift F hf))
    | zero => simp only [map_zero]; exact continuous_const
    | add _ _ ih jh => simp only [map_add]; exact ih.add jh
    | smul c _ ih => simp only [map_smul]; exact (continuous_const (y := c)).smul ih
  · intro γ X h y l
    induction y using inductionOn F with
    | gen T f hf x => exact T.isGKModule.2.2.1 γ X h x (l.comp (lift F hf))
    | zero => simp only [map_zero]; exact hasDerivAt_const _ _
    | add _ _ ih jh => simp only [map_add]; exact ih.add jh
    | smul c _ ih => simp only [map_smul]; exact ih.const_smul c
  · intro k a y
    induction y using inductionOn F with
    | gen T f hf x => exact congrArg (lift F hf) (T.isGKModule.2.2.2 k a x)
    | zero => simp
    | add _ _ ih jh => simp only [map_add,ih,jh]
    | smul c _ ih => simp only [map_smul,ih]

/-- The pair module generated by the allowed coefficients. -/
def rep : ModuleRep.{u,v,max u v w} P where
  Space := wordSpace F
  groupAction := group F
  lieAction := lie F
  isGKModule := isGKModule F

/-- Evaluate at the empty word. -/
def eval : (rep F).Space →ₗ[ℂ] E where
  toFun y := y.val []
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lift_intertwines (hf : F T f) : T.Intertwines (rep F) (lift F hf) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem eval_lift (hf : F T f) : (eval F).comp (lift F hf) = f := rfl

theorem unique_lift (hf : F T f) (g : T.Space →ₗ[ℂ] (rep F).Space)
    (hg : T.Intertwines (rep F) g) (he : (eval F).comp g = f) : g = lift F hf := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext l
  induction l generalizing x with
  | nil => exact LinearMap.congr_fun he x
  | cons a l ih =>
    cases a with
    | inl k =>
      have h := ih (T.groupAction k x)
      rw [hg.1] at h
      exact h
    | inr b =>
      have h := ih (T.lieAction b x)
      rw [hg.2] at h
      exact h

end wordSpace
universe u' v'
variable {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}
  {i : Q.RelativePairHom P}

/-- Restriction along a geometric map has a right adjoint in any module
universe containing the group and Lie algebra of the target pair. -/
theorem exists_rightAdjointValue (hi : i.IsGeometric) (V : ModuleRep.{u',v',max u v w} Q) :
    ∃ (W : ModuleRep.{u,v,max u v w} P) (c : W.Space →ₗ[ℂ] V.Space),
      IsRightAdjointValue i V W c := by
  let F := fun (T : ModuleRep.{u,v,max u v w} P) (f : T.Space →ₗ[ℂ] V.Space) =>
    (T.restrictAlong i hi).Intertwines V f
  refine ⟨wordSpace.rep F,wordSpace.eval F,hi,?_,?_,?_⟩
  · intro k x
    exact LinearMap.congr_fun (wordSpace.ext_gen F
      (a := (wordSpace.eval F).comp ((wordSpace.rep F).groupAction (i.groupHom k)))
      (b := (V.groupAction k).comp (wordSpace.eval F)) (fun _ _ hf y => hf.1 k y)) x
  · intro a x
    exact LinearMap.congr_fun (wordSpace.ext_gen F
      (a := (wordSpace.eval F).comp ((wordSpace.rep F).lieAction (i.lieHom a)))
      (b := (V.lieAction a).comp (wordSpace.eval F)) (fun _ _ hf y => hf.2 a y)) x
  · intro T f hk ha
    have hf : F T f := ⟨hk,ha⟩
    exact ⟨wordSpace.lift F hf,⟨wordSpace.lift_intertwines F hf,wordSpace.eval_lift F hf⟩,
      fun g h => wordSpace.unique_lift F hf g h.1 h.2⟩

end Langlands.Archimedean.HarishChandraPair.ModuleRep
