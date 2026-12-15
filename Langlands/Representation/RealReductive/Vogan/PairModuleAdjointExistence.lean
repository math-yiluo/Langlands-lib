import Langlands.Representation.RealReductive.Vogan.CohomologicalInduction
import Langlands.Representation.Archimedean.GKModuleProduct

/-! # Right adjoints and injective embeddings for Harish-Chandra pairs -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Langlands.Archimedean.HarishChandraPair.ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
open FiniteVectors

variable {K L : Type} [Group K] [TopologicalSpace K] [LieRing L] [LieAlgebra ℂ L]
  {P : HarishChandraPair K L}

namespace WordModel
variable {W : Type} [AddCommGroup W] [Module ℂ W]

/-- Apply the operators in the order in which the letters occur. -/
def act (T : ModuleRep.{0,0,0} P) : List (K ⊕ L) → Module.End ℂ T.Space
  | [] => LinearMap.id
  | .inl k :: w => (act T w).comp (T.groupAction k)
  | .inr X :: w => (act T w).comp (T.lieAction X)

private abbrev pair (T U : ModuleRep.{0,0,0} P) : ModuleRep.{0,0,0} P where
  Space := T.Space × U.Space
  groupAction := T.groupAction.prod U.groupAction
  lieAction := gkProductLie T.lieAction U.lieAction
  isGKModule := IsGKModule.prod _ _ P T.isGKModule U.isGKModule

private theorem act_pair (T U : ModuleRep.{0,0,0} P) (w : List (K ⊕ L)) (x : T.Space) (y : U.Space) :
    act (pair T U) w (x,y) = (act T w x, act U w y) := by
  induction w generalizing x y with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | inl k => exact ih (T.groupAction k x) (U.groupAction k y)
    | inr X => exact ih (T.lieAction X x) (U.lieAction X y)

/-- The admissible coefficient maps are closed under addition on a product. -/
structure Tests (P : HarishChandraPair K L) (W : Type) [AddCommGroup W] [Module ℂ W] where
  allowed : (T : ModuleRep.{0,0,0} P) → (T.Space →ₗ[ℂ] W) → Prop
  witness : ∃ T f, allowed T f
  sum : ∀ T U f g, allowed T f → allowed U g → allowed (pair T U) (LinearMap.coprod f g)

namespace Tests
variable (R : Tests P W)

/-- Coefficients obtained by testing a vector of a pair module on all words. -/
def space : Submodule ℂ (List (K ⊕ L) → W) where
  carrier := {v | ∃ T f, R.allowed T f ∧ ∃ x : T.Space, v = fun w => f (act T w x)}
  zero_mem' := by
    obtain ⟨T,f,hf⟩ := R.witness
    exact ⟨T,f,hf,0,by ext w; simp⟩
  add_mem' := by
    rintro _ _ ⟨T,f,hf,x,rfl⟩ ⟨U,g,hg,y,rfl⟩
    exact ⟨_,_,R.sum T U f g hf hg,(x,y),by ext w; rw [act_pair]; rfl⟩
  smul_mem' := by
    rintro a _ ⟨T,f,hf,x,rfl⟩
    exact ⟨T,f,hf,a • x,by ext w; simp⟩

variable {R} {T : ModuleRep.{0,0,0} P} {f : T.Space →ₗ[ℂ] W}

def coeff (hf : R.allowed T f) : T.Space →ₗ[ℂ] R.space where
  toFun x := ⟨fun w => f (act T w x),T,f,hf,x,rfl⟩
  map_add' x y := by ext w; simp
  map_smul' a x := by ext w; simp

private theorem exists_coeff (v : R.space) : ∃ T f, ∃ hf : R.allowed T f, ∃ x, v = coeff hf x := by
  obtain ⟨T,f,hf,x,h⟩ := v.property
  exact ⟨T,f,hf,x,Subtype.ext h⟩

variable (R)
def shift (a : K ⊕ L) : Module.End ℂ R.space where
  toFun v := ⟨fun w => v.val (a :: w),by
    obtain ⟨T,f,hf,x,rfl⟩ := exists_coeff v
    cases a with
    | inl k => exact (coeff hf (T.groupAction k x)).property
    | inr X => exact (coeff hf (T.lieAction X x)).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shiftK (hf : R.allowed T f) (k : K) (x : T.Space) :
    R.shift (.inl k) (coeff hf x) = coeff hf (T.groupAction k x) := rfl
private theorem shiftL (hf : R.allowed T f) (X : L) (x : T.Space) :
    R.shift (.inr X) (coeff hf x) = coeff hf (T.lieAction X x) := rfl

def groupAct : Representation ℂ K R.space where
  toFun k := R.shift (.inl k)
  map_one' := by
    apply LinearMap.ext
    intro v
    obtain ⟨T,f,hf,x,rfl⟩ := exists_coeff v
    rw [shiftK, map_one]; rfl
  map_mul' k l := by
    apply LinearMap.ext
    intro v
    obtain ⟨T,f,hf,x,rfl⟩ := exists_coeff v
    rw [Module.End.mul_apply, shiftK, shiftK, shiftK, map_mul]; rfl

def lieAct : L →ₗ⁅ℂ⁆ Module.End ℂ R.space where
  toFun X := R.shift (.inr X)
  map_add' X Y := by
    apply LinearMap.ext
    intro v
    obtain ⟨T,f,hf,x,rfl⟩ := exists_coeff v
    simp only [shiftL,map_add,LinearMap.add_apply]
  map_smul' c X := by
    apply LinearMap.ext
    intro v
    obtain ⟨T,f,hf,x,rfl⟩ := exists_coeff v
    simp only [shiftL,map_smul,LinearMap.smul_apply,RingHom.id_apply]
  map_lie' {X Y} := by
    apply LinearMap.ext
    intro v
    obtain ⟨T,f,hf,x,rfl⟩ := exists_coeff v
    simp only [shiftL,LieHom.map_lie,LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply,Module.End.mul_apply,map_sub]

private theorem compatible : P.IsGKModule R.groupAct R.lieAct := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v
    obtain ⟨T,f,hf,x,rfl⟩ := exists_coeff v
    have : Module.Finite ℂ (orbitSpan T.groupAction x) := T.isGKModule.1 x
    apply Submodule.finiteDimensional_of_le (S₂ := (orbitSpan T.groupAction x).map (coeff hf))
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact ⟨_,action_mem_orbitSpan T.groupAction k x,rfl⟩
  · intro v l
    obtain ⟨T,f,hf,x,rfl⟩ := exists_coeff v
    exact T.isGKModule.2.1 x (l.comp (coeff hf))
  · intro γ X h v l
    obtain ⟨T,f,hf,x,rfl⟩ := exists_coeff v
    exact T.isGKModule.2.2.1 γ X h x (l.comp (coeff hf))
  · intro k X v
    obtain ⟨T,f,hf,x,rfl⟩ := exists_coeff v
    exact congrArg (coeff hf) (T.isGKModule.2.2.2 k X x)

abbrev model : ModuleRep.{0,0,0} P where
  Space := R.space
  groupAction := R.groupAct
  lieAction := R.lieAct
  isGKModule := R.compatible

def eval : R.model.Space →ₗ[ℂ] W where
  toFun v := v.val []
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem recover (g : T.Space →ₗ[ℂ] R.model.Space) (hg : T.Intertwines R.model g)
    (x : T.Space) (w : List (K ⊕ L)) : (g x).val w = R.eval (g (act T w x)) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | inl k =>
      specialize ih (T.groupAction k x)
      rw [hg.1] at ih
      exact ih
    | inr X =>
      specialize ih (T.lieAction X x)
      rw [hg.2] at ih
      exact ih

theorem lift_unique (hf : R.allowed T f) :
    ∃! g : T.Space →ₗ[ℂ] R.model.Space, T.Intertwines R.model g ∧ R.eval.comp g = f := by
  refine ⟨coeff hf,⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,rfl⟩,?_⟩
  rintro g ⟨hg,he⟩
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext w
  exact (R.recover g hg x w).trans (DFunLike.congr_fun he (act T w x))
end Tests
end WordModel

private abbrev trivialModule (P : HarishChandraPair K L) : ModuleRep.{0,0,0} P where
  Space := ℂ
  groupAction := Representation.trivial ℂ K ℂ
  lieAction := 0
  isGKModule := by
    refine ⟨fun v => ?_,fun v l => (show Continuous (fun _ : K => l v) from continuous_const),?_,?_⟩
    · unfold IsFiniteVector
      infer_instance
    · intro γ X _ v l
      change HasDerivAt (fun _ : ℝ => l v) (l 0) 0
      rw [map_zero]
      exact hasDerivAt_const _ _
    · intro k X v
      rfl

variable {K' L' : Type} [Group K'] [TopologicalSpace K'] [LieRing L'] [LieAlgebra ℂ L']
  {Q : HarishChandraPair K' L'}

private def along (i : P.RelativePairHom Q) (D : ModuleRep.{0,0,0} P) : WordModel.Tests Q D.Space where
  allowed T f :=
    (∀ k x, f (T.groupAction (i.groupHom k) x) = D.groupAction k (f x)) ∧
    ∀ X x, f (T.lieAction (i.lieHom X) x) = D.lieAction X (f x)
  witness := ⟨trivialModule Q,0,by simp⟩
  sum := by
    intro T U f g hf hg
    constructor
    · rintro k ⟨x,y⟩
      exact (congrArg₂ (· + ·) (hf.1 k x) (hg.1 k y)).trans (map_add (D.groupAction k) _ _).symm
    · rintro X ⟨x,y⟩
      exact (congrArg₂ (· + ·) (hf.2 X x) (hg.2 X y)).trans (map_add (D.lieAction X) _ _).symm

/-- Existence of the right adjoint to restriction for a geometric map of small pairs. -/
def RightAdjointExistence (i : P.RelativePairHom Q) (D : ModuleRep.{0,0,0} P) : Prop :=
  i.IsGeometric → ∃ (V : ModuleRep.{0,0,0} Q) (e : V.Space →ₗ[ℂ] D.Space), IsRightAdjointValue i D V e

theorem rightAdjointExistence (i : P.RelativePairHom Q) (D : ModuleRep.{0,0,0} P) :
    RightAdjointExistence i D := by
  intro hi
  let R := along i D
  refine ⟨R.model,R.eval,hi,?_,?_,fun T f hK hL => R.lift_unique (T := T) (f := f) ⟨hK,hL⟩⟩
  · intro k v
    obtain ⟨T,f,hf,x,rfl⟩ := WordModel.Tests.exists_coeff v
    exact hf.1 k x
  · intro X v
    obtain ⟨T,f,hf,x,rfl⟩ := WordModel.Tests.exists_coeff v
    exact hf.2 X x

private def allMaps (D : ModuleRep.{0,0,0} P) : WordModel.Tests P D.Space where
  allowed _ _ := True
  witness := ⟨D,0,trivial⟩
  sum := fun _ _ _ _ _ _ => trivial

/-- Every small pair module admits an injective intertwiner into an injective object. -/
def InjectiveEmbedding (D : ModuleRep.{0,0,0} P) : Prop :=
  ∃ (I : ModuleRep.{0,0,0} P) (j : D.Space →ₗ[ℂ] I.Space),
    I.IsInjective ∧ D.Intertwines I j ∧ Function.Injective j

theorem injectiveEmbedding (D : ModuleRep.{0,0,0} P) : InjectiveEmbedding D := by
  let R := allMaps D
  obtain ⟨j,⟨hj,he⟩,_⟩ := R.lift_unique (T := D) (f := LinearMap.id) trivial
  refine ⟨R.model,j,?_,hj,Function.LeftInverse.injective (g := R.eval) (fun x => LinearMap.congr_fun he x)⟩
  intro X Y i f hi hinj hf
  obtain ⟨s,hs⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  obtain ⟨g,⟨hg,heg⟩,_⟩ := R.lift_unique (T := Y) (f := (R.eval.comp f).comp s) trivial
  refine ⟨g,hg,?_⟩
  apply (R.lift_unique (T := X) (f := R.eval.comp f) trivial).unique _ ⟨hf,rfl⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k x
    exact (congrArg g (hi.1 k x)).trans (hg.1 k (i x))
  · intro A x
    exact (congrArg g (hi.2 A x)).trans (hg.2 A (i x))
  · rw [← LinearMap.comp_assoc, heg, LinearMap.comp_assoc, hs, LinearMap.comp_id]

#check RightAdjointExistence
#check InjectiveEmbedding
end Langlands.Archimedean.HarishChandraPair.ModuleRep
