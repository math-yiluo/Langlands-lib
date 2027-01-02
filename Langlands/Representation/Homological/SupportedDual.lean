import Langlands.Representation.Homological.RegularEvaluation
import Langlands.Representation.Category.Contragredient
import Langlands.Representation.MatrixCoefficient.LawsProof
import Langlands.Representation.Category.SubrepresentationSums

/-! # Smooth functionals with support conditions on their coefficients -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
open CategoryTheory Opposite
open Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.GroupAction
universe u v

namespace Langlands.SmoothRep

/-- An ideal of subsets invariant by both translations. -/
structure SupportCondition (G : Type u) [Group G] where
  Small : Set G → Prop
  empty : Small ∅
  mono : ∀ {s t}, s ⊆ t → Small t → Small s
  union : ∀ {s t}, Small s → Small t → Small (s ∪ t)
  left : ∀ (g : G) {s}, Small s → Small ((g * ·) ⁻¹' s)
  right : ∀ (g : G) {s}, Small s → Small ((· * g) ⁻¹' s)

namespace SupportCondition

variable {G : Type u} [Group G]

/-- No support restriction. -/
def all (G : Type u) [Group G] : SupportCondition G where
  Small _ := True
  empty := trivial
  mono _ _ := trivial
  union _ _ := trivial
  left _ {_} _ := trivial
  right _ {_} _ := trivial

/-- Impose both support restrictions. -/
def inter (S T : SupportCondition G) : SupportCondition G where
  Small s := S.Small s ∧ T.Small s
  empty := ⟨S.empty, T.empty⟩
  mono h p := ⟨S.mono h p.1, T.mono h p.2⟩
  union p q := ⟨S.union p.1 q.1, T.union p.2 q.2⟩
  left g {_} p := ⟨S.left g p.1, T.left g p.2⟩
  right g {_} p := ⟨S.right g p.1, T.right g p.2⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Containment in a compact subset. -/
def compact (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    SupportCondition G where
  Small s := ∃ K : Set G, IsCompact K ∧ s ⊆ K
  empty := ⟨∅, isCompact_empty, Set.Subset.rfl⟩
  mono h := fun ⟨K, hK, t⟩ => ⟨K, hK, h.trans t⟩
  union := fun ⟨K, hK, s⟩ ⟨L, hL, t⟩ => ⟨K ∪ L, hK.union hL, Set.union_subset_union s t⟩
  left g := fun ⟨_, hK, s⟩ => ⟨_, (Homeomorph.mulLeft g).isCompact_preimage.mpr hK,
    Set.preimage_mono s⟩
  right g := fun ⟨_, hK, s⟩ => ⟨_, (Homeomorph.mulRight g).isCompact_preimage.mpr hK,
    Set.preimage_mono s⟩

variable (S : SupportCondition G) (X : SmoothRep.{0,u,v} ℂ G)

/-- We use inverse arguments so that left translation acts on the vector
and right translation on the functional. -/
def coeff (l : Module.Dual ℂ X) (x : X) (g : G) : ℂ := l (X.representation g⁻¹ x)

omit [IsTopologicalGroup G] in
theorem coeff_left (l : Module.Dual ℂ X) (x : X) (h g : G) :
    coeff X l (X.representation h x) g = coeff X l x (h⁻¹ * g) := by
  simp only [coeff, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]

omit [IsTopologicalGroup G] in
theorem coeff_right (l : Module.Dual ℂ X) (x : X) (h g : G) :
    coeff X (X.representation.dual h l) x g = coeff X l x (g * h) := by
  change l (X.representation h⁻¹ (X.representation g⁻¹ x)) = _
  simp only [coeff, mul_inv_rev, map_mul, Module.End.mul_apply]

/-- Smooth linear forms with the indicated bound for each vector separately. -/
def space : Subrepresentation X.contragredient.representation where
  toSubmodule := {
    carrier := { l : SmoothDual X.representation | ∀ x : X, S.Small (Function.support (coeff X l.val x)) }
    zero_mem' := fun x => S.mono (fun _ h => (h rfl).elim) S.empty
    add_mem' := by
      intro l m hl hm x
      exact S.mono (Function.support_add _ _) (S.union (hl x) (hm x))
    smul_mem' := by
      intro c l hl x
      refine S.mono ?_ (hl x)
      intro g hg he
      apply hg
      change c • coeff X l.val x g = 0
      rw [he, smul_zero] }
  apply_mem_toSubmodule h l hl := by
    intro x
    exact S.mono (fun g hg => fun he => hg ((coeff_right X l.val x h g).trans he))
      (S.right h (hl x))

/-- The smooth representation formed by the supported functionals. -/
def obj : SmoothRep.{0,u,v} ℂ G := X.contragredient.subrepresentation (S.space X)

/-- Forget the support condition and smoothness. -/
abbrev val (l : S.obj X) : Module.Dual ℂ X := l.val.val

theorem small (l : S.obj X) (x : X) : S.Small (Function.support (coeff X (S.val X l) x)) :=
  l.property x

theorem ext {l m : S.obj X} (h : ∀ x : X, S.val X l x = S.val X m x) : l = m :=
  Subtype.ext (Subtype.ext (LinearMap.ext h))

variable {X} {Y : SmoothRep.{0,u,v} ℂ G}

/-- Pull back a supported functional. -/
def pull (a : X ⟶ Y) : S.obj Y ⟶ S.obj X :=
  ofHom {
    toLinearMap :=
      ((hom (contragredientHom a)).toLinearMap.comp (S.space Y).toSubmodule.subtype).codRestrict
        (S.space X).toSubmodule (by
          intro l x
          refine S.mono ?_ (S.small Y l (hom a x))
          intro g hg he
          apply hg
          change S.val Y l (hom a (X.representation g⁻¹ x)) = 0
          rw [(hom a).isIntertwining]
          exact he)
    isIntertwining' g := LinearMap.ext fun l => Subtype.ext
      (Representation.IntertwiningMap.isIntertwining _ _ (hom (contragredientHom a)) g l.val) }

/-- The contravariant functor of supported smooth functionals. -/
def dual : (SmoothRep.{0,u,v} ℂ G)ᵒᵖ ⥤ SmoothRep.{0,u,v} ℂ G where
  obj X := S.obj X.unop
  map a := S.pull a.unop
  map_id _ := by rfl
  map_comp _ _ := by rfl

instance dual_additive : S.dual.{u,v}.Additive where
  map_add {X Y f g} := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun l => ?_)
    exact S.ext Y.unop fun x => map_add (S.val X.unop l) (hom f.unop x) (hom g.unop x)

variable {S} {T : SupportCondition G}

/-- Relaxing the support bound gives a natural inclusion. -/
def inclusion (h : ∀ s, S.Small s → T.Small s) : S.dual.{u,v} ⟶ T.dual.{u,v} where
  app X := subrepresentationInclusion (A := X.unop.contragredient)
    (S := S.space X.unop) (T := T.space X.unop) (fun _ hl x => h _ (hl x))
  naturality _ _ _ := by rfl

section Regular

variable (X : SmoothRep.{0,u,v} ℂ G)

/-- With the compact bound the coefficient is a test function. -/
def test (l : (compact G).obj X) (x : X) : SchwartzBruhat G :=
  ⟨coeff X ((compact G).val X l) x,
    (matrixCoefficient_isLocallyConstant X.representation ((compact G).val X l) x
      (X.isSmooth x)).comp_continuous continuous_inv, by
        obtain ⟨_, hK, hs⟩ := (compact G).small X l x
        exact HasCompactSupport.of_support_subset_isCompact hK hs⟩

/-- Forming all the coefficients simultaneously intertwines the remaining
right action. -/
def toRegularMap : ((compact G).obj X).representation.IntertwiningMap (regularHomAction X) where
  toLinearMap := {
    toFun l := {
      toLinearMap := {
        toFun := test X l
        map_add' x y := Subtype.ext (funext fun g => by
          change coeff X ((compact G).val X l) (x + y) g =
            coeff X ((compact G).val X l) x g + coeff X ((compact G).val X l) y g
          simp only [coeff, map_add])
        map_smul' c x := Subtype.ext (funext fun g => by
          change coeff X ((compact G).val X l) (c • x) g = c • coeff X ((compact G).val X l) x g
          simp only [coeff, map_smul]) }
      isIntertwining' h := LinearMap.ext fun x => Subtype.ext (funext fun g =>
        (coeff_left X ((compact G).val X l) x h g).trans (leftTests_apply h (test X l x) g).symm) }
    map_add' _ _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ => Subtype.ext rfl)
    map_smul' _ _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ => Subtype.ext rfl) }
  isIntertwining' h := LinearMap.ext fun l => Representation.IntertwiningMap.ext
    (LinearMap.ext fun x => Subtype.ext (funext fun g =>
      (coeff_right X ((compact G).val X l) x h g).trans (rightTests_apply h (test X l x) g).symm))

variable (G) in
/-- Pass from compactly supported functionals to smooth regular Hom. -/
def toRegular : (compact G).dual.{u,max u v} ⟶ regularHom.{u,v} G where
  app X := ofHom (smoothLift ((compact G).obj X.unop).isSmooth (toRegularMap X.unop))
  naturality X Y a := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun l => Subtype.ext ?_)
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun x => Subtype.ext (funext fun g => ?_))
    exact congrArg ((compact G).val X.unop l)
      (Representation.IntertwiningMap.isIntertwining _ _ (hom a.unop) g⁻¹ x)

/-- Evaluation at the identity determines every left intertwiner. -/
theorem eval_one (f : X.representation.IntertwiningMap leftTests) (x : X) (g : G) :
    f (X.representation g⁻¹ x) 1 = f x g := by
  rw [f.isIntertwining, leftTests_apply, inv_inv, mul_one]

variable (A : SmoothRep.{0,u,max u v} ℂ G)

/-- The inverse on vectors is evaluation at the identity. -/
def atOne (f : (regularHom.{u,v} G).obj (op A)) : (compact G).obj A := by
  let t := regularHomVal A f
  let l : Module.Dual ℂ A := {
    toFun x := t x 1
    map_add' x y := congrArg (fun b : SchwartzBruhat G => b 1) (map_add t x y)
    map_smul' c x := congrArg (fun b : SchwartzBruhat G => b 1) (map_smul t c x) }
  have hl : IsSmoothVector A.representation.dual l := by
    obtain ⟨K, hK⟩ := f.property
    refine ⟨K, fun k => LinearMap.ext fun x => ?_⟩
    change t (A.representation (k : G)⁻¹ x) 1 = t x 1
    calc
      _ = t x k := eval_one A t x k
      _ = regularHomAction A k t x 1 := by rw [regularHomAction_apply, one_mul]
      _ = t x 1 := congrArg (fun a : A.representation.IntertwiningMap leftTests => a x 1) (hK k)
  refine ⟨⟨l, hl⟩, fun x => ?_⟩
  have e : coeff A l x = (t x : G → ℂ) := funext (eval_one A t x)
  change ∃ K, IsCompact K ∧ Function.support (coeff A l x) ⊆ K
  rw [e]
  exact ⟨_, (t x).hasCompactSupport, subset_closure⟩

theorem atOne_toRegular (l : (compact G).obj A) :
    atOne A (hom ((toRegular.{u,v} G).app (op A)) l) = l := by
  refine (compact G).ext A fun x => ?_
  change (compact G).val A l (A.representation (1 : G)⁻¹ x) = (compact G).val A l x
  rw [inv_one, map_one]
  rfl

theorem toRegular_atOne (f : (regularHom.{u,v} G).obj (op A)) :
    hom ((toRegular.{u,v} G).app (op A)) (atOne A f) = f :=
  Subtype.ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x =>
    Subtype.ext (funext (eval_one A (regularHomVal A f) x))))

instance isIso_toRegular_app (X : (SmoothRep.{0,u,max u v} ℂ G)ᵒᵖ) :
    IsIso ((toRegular.{u,v} G).app X) := by
  have : Mono ((toRegular.{u,v} G).app X) := (mono_iff_injective _).mpr
    (Function.LeftInverse.injective (atOne_toRegular X.unop))
  have : Epi ((toRegular.{u,v} G).app X) := (epi_iff_surjective _).mpr
    (Function.RightInverse.surjective (toRegular_atOne X.unop))
  exact isIso_of_mono_of_epi _

variable (G) in
/-- The dual with compact coefficient supports realizes smooth regular Hom,
naturally on the entire smooth representation category. -/
def compactIso : (compact G).dual.{u,max u v} ≅ regularHom.{u,v} G :=
  NatIso.ofComponents (fun X => asIso ((toRegular.{u,v} G).app X))
    (fun f => (toRegular.{u,v} G).naturality f)


end Regular
end SupportCondition
end Langlands.SmoothRep
