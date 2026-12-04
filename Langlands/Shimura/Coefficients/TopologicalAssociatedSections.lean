import Langlands.Topology.LocalHomeomorphLocallyConstant
import Langlands.Shimura.Coefficients.CrossCover

/-! # Sections of associated sheaves on local homeomorphisms

On the site of local homeomorphisms over a topological space, the sections of the sheaf
associated with a cover `Y` with group action and a coefficient action `M`, over a test
object `U`, are the `G`-equivariant locally constant functions on the domain of `Y.V ⨯ U`
(`topologicalAssociatedSectionsIso`, `constantTopologicalAssociatedSectionsIso`). -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Langlands.Shimura.Coefficients

open TopCat.LocalHomeomorphOver

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X : TopCat.{u}} (R : Type u) [CommRing R]
  {G : Type u} [Group G] (Y : Action X.LocalHomeomorphOver G)
  (M : Action (ModuleCat.{u} R) G) (U : X.LocalHomeomorphOver)

local instance : HasLimitsOfShape (SingleObj G) (ModuleCat.{u} R) := ModuleCat.hasLimitsOfShape

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R
set_option hygiene false in
local notation "J" => topology X
set_option hygiene false in
local notation "Z" => Y.V ⨯ U
set_option hygiene false in
local notation "F" => ((locallyConstantSheaf X R).mapAction G).obj M
set_option hygiene false in
local notation "P" => (invariantDiagram J Y).obj F

/-- The deck map on the domain of the product with the given test object. -/
def productDeckPoint (g : G) : (Z).left → (Z).left :=
  (prod.map (Y.ρ g).asHom (𝟙 U)).left

@[simp] theorem productDeckPoint_one (x : (Z).left) :
    productDeckPoint Y U 1 x = x := by
  simp [productDeckPoint]

theorem productDeckPoint_mul (g h : G) (x : (Z).left) :
    productDeckPoint Y U (g * h) x =
      productDeckPoint Y U g (productDeckPoint Y U h x) := by
  unfold productDeckPoint
  rw [map_mul, End.mul_asHom]
  have he : prod.map ((Y.ρ h).asHom ≫ (Y.ρ g).asHom) (𝟙 U) =
      prod.map (Y.ρ h).asHom (𝟙 U) ≫ prod.map (Y.ρ g).asHom (𝟙 U) := by
    rw [prod.map_map, Category.id_comp]
  rw [he]
  rfl

/-- The invariant sections in the locally constant function description. -/
def topologicalAssociatedSections : Submodule R (LocallyConstant (Z).left M.V) where
  carrier := {t | ∀ (g : G) (x : (Z).left),
    t (productDeckPoint Y U g x) = (M.ρ g).asHom (t x)}
  zero_mem' := fun _ _ => by simp
  add_mem' {s t} hs ht := fun g x => by simp [hs g x, ht g x]
  smul_mem' r t ht := fun g x => by simp [ht g x]

private def associatedSectionsEval : Sheaf J Mod ⥤ Mod :=
  sheafToPresheaf J Mod ⋙ (evaluation _ _).obj (op U)

private instance : PreservesLimitsOfShape (SingleObj G) (associatedSectionsEval R U) := by
  unfold associatedSectionsEval
  infer_instance

private theorem invariantDiagram_eval_act (g : G) (t : LocallyConstant (Z).left M.V) (x : (Z).left) :
    id (α := LocallyConstant (Z).left M.V)
      (((associatedSectionsEval R U).map ((P).map (id (α := SingleObj.star G ⟶ SingleObj.star G) g))) t) x =
      (M.ρ g).asHom (t (productDeckPoint Y U g⁻¹ x)) := rfl

private def topologicalAssociatedSectionsCone : Cone (P ⋙ associatedSectionsEval R U) where
  pt := ModuleCat.of R (topologicalAssociatedSections R Y M U)
  π :=
    { app := fun _ => ModuleCat.ofHom (topologicalAssociatedSections R Y M U).subtype
      naturality := by
        intro i j g
        cases i
        cases j
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro t
        apply LocallyConstant.ext
        intro x
        change t.1 x = (M.ρ g).asHom (t.1 (productDeckPoint Y U g⁻¹ x))
        rw [← t.2 g, ← productDeckPoint_mul, mul_inv_cancel, productDeckPoint_one] }

private def topologicalAssociatedSectionsIsLimit :
    IsLimit (topologicalAssociatedSectionsCone R Y M U) where
  lift c := ModuleCat.ofHom
    { toFun := fun v => ⟨c.π.app (SingleObj.star G) v, by
        intro g x
        have e := c.w (j := SingleObj.star G) (j' := SingleObj.star G) g
        have e' := congrArg (fun h => id (α := LocallyConstant (Z).left M.V) (h v) (productDeckPoint Y U g x)) e
        have key : id (α := LocallyConstant (Z).left M.V) ((c.π.app (SingleObj.star G) ≫
            (P ⋙ associatedSectionsEval R U).map (id (α := SingleObj.star G ⟶ SingleObj.star G) g)) v) (productDeckPoint Y U g x) =
            (M.ρ g).asHom (id (α := LocallyConstant (Z).left M.V) (c.π.app (SingleObj.star G) v) x) := by
          change (M.ρ g).asHom (id (α := LocallyConstant (Z).left M.V) (c.π.app (SingleObj.star G) v)
            (productDeckPoint Y U g⁻¹ (productDeckPoint Y U g x))) = _
          rw [← productDeckPoint_mul, inv_mul_cancel, productDeckPoint_one]
        exact e'.symm.trans key⟩
      map_add' _ _ := by apply Subtype.ext; exact map_add _ _ _
      map_smul' _ _ := by apply Subtype.ext; exact map_smul _ _ _ }
  fac c j := by cases j; rfl
  uniq c f hf := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact congrArg (fun h => h v) (hf (SingleObj.star G))

/-- Evaluating the invariant-sheaf limit gives the module of equivariant locally constant
sections on the domain of the product. -/
def topologicalAssociatedSectionsIso : (associated J Y F).obj.obj (op U) ≅
    ModuleCat.of R (topologicalAssociatedSections R Y M U) :=
  (isLimitOfPreserves (associatedSectionsEval R U) (limit.isLimit P)).conePointUniqueUpToIso
    (topologicalAssociatedSectionsIsLimit R Y M U)

@[reassoc] theorem topologicalAssociatedSectionsIso_hom_subtype :
    (topologicalAssociatedSectionsIso R Y M U).hom ≫
        ModuleCat.ofHom (topologicalAssociatedSections R Y M U).subtype =
      (inclusion J Y F).hom.app (op U) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (SingleObj.star G)

/-- The same section description for the constant-associated construction. -/
def constantTopologicalAssociatedSectionsIso [HasSheafify J Mod] :
    ((constantAssociatedFunctor J Y).obj M).obj.obj (op U) ≅
      ModuleCat.of R (topologicalAssociatedSections R Y M U) :=
  (associatedSectionsEval R U).mapIso ((associatedFunctor J Y).mapIso
    ((Functor.mapActionCongr G (constantSheafLocallyConstantIso X R)).app M)) ≪≫
      topologicalAssociatedSectionsIso R Y M U

section ConstantNaturality

variable [HasSheafify J Mod]

/-- The locally constant function on the cover obtained from an associated section. -/
abbrev constantAssociatedSectionFunction
    (s : ((constantAssociatedFunctor J Y).obj M).obj.obj (op U)) : LocallyConstant (Z).left M.V :=
  ((constantTopologicalAssociatedSectionsIso R Y M U).hom s).val

local notation "L" => locallyConstantSheaf X R
local notation "C" => constantSheaf J Mod
local notation "η" => constantSheafLocallyConstantIso X R
local notation "K" => ((C).mapAction G).obj M

private theorem constantAssociatedSectionFunction_eq
    (s : ((constantAssociatedFunctor J Y).obj M).obj.obj (op U)) :
    constantAssociatedSectionFunction R Y M U s =
      ((η).hom.app M.V).hom.app (op Z) ((inclusion J Y K).hom.app (op U) s) := by
  have h := topologicalAssociatedSectionsIso_hom_subtype R Y M U
  let β := ((Functor.mapActionCongr G η).hom.app M)
  have he := congrArg (fun a => a.hom.app (op U) s) (inclusion_natural J Y β)
  change ((topologicalAssociatedSectionsIso R Y M U).hom
    (((associatedFunctor J Y).map β).hom.app (op U) s)).val = _
  change ((inclusion J Y F).hom.app (op U)
      (((associatedFunctor J Y).map β).hom.app (op U) s)) = _ at he
  exact (ConcreteCategory.congr_hom h _).trans he

/-- Restricting an associated section to a smaller open restricts the same
locally constant function on the inverse images. -/
theorem constantAssociatedSectionFunction_restrict {U' : X.LocalHomeomorphOver} (b : U' ⟶ U)
    (s : ((constantAssociatedFunctor J Y).obj M).obj.obj (op U)) (x : (Y.V ⨯ U').left) :
    constantAssociatedSectionFunction R Y M U'
      (((constantAssociatedFunctor J Y).obj M).obj.map b.op s) x =
      constantAssociatedSectionFunction R Y M U s ((prod.map (𝟙 Y.V) b).left x) := by
  simp only [constantAssociatedSectionFunction_eq]
  have h₁ := NatTrans.naturality_apply (inclusion J Y K).hom b.op s
  have h₂ := NatTrans.naturality_apply ((η).hom.app M.V).hom (prod.map (𝟙 Y.V) b).op
    ((inclusion J Y K).hom.app (op U) s)
  refine (congrArg (fun v => id (α := LocallyConstant (Y.V ⨯ U').left M.V)
    (((η).hom.app M.V).hom.app (op (Y.V ⨯ U')) v) x) h₁).trans ?_
  exact congrArg (fun f : LocallyConstant (Y.V ⨯ U').left M.V => f x) h₂

/-- At a fixed cover, the map of coefficient actions is applied to the values
of the locally constant function. -/
theorem constantAssociatedSectionFunction_map {N : Action Mod G} (c : M ⟶ N)
    (s : ((constantAssociatedFunctor J Y).obj M).obj.obj (op U)) (x : (Z).left) :
    constantAssociatedSectionFunction R Y N U
      (((constantAssociatedFunctor J Y).map c).hom.app (op U) s) x =
      c.hom (constantAssociatedSectionFunction R Y M U s x) := by
  simp only [constantAssociatedSectionFunction_eq]
  let t := (inclusion J Y K).hom.app (op U) s
  have hinc := congrArg (fun f => f.hom.app (op U) s)
    (inclusion_natural J Y (((C).mapAction G).map c))
  change (inclusion J Y (((C).mapAction G).obj N)).hom.app (op U)
      (((constantAssociatedFunctor J Y).map c).hom.app (op U) s) =
    ((C).map c.hom).hom.app (op Z) t at hinc
  rw [hinc]
  have he := congrArg (fun f => f.hom.app (op Z) t) ((η).hom.naturality c.hom)
  exact congrArg (fun f : LocallyConstant (Z).left N.V => f x) he

/-- A cross-cover map pulls the function back along the cover map and applies
the fixed coefficient morphism to its values. -/
theorem constantAssociatedSectionFunction_crossCover {H : Type u} [Group H]
    {Y' : Action X.LocalHomeomorphOver H} (φ : H →* G)
    (b : Y' ⟶ (Action.res X.LocalHomeomorphOver φ).obj Y)
    {N : Action Mod H} (c : (Action.res Mod φ).obj M ⟶ N)
    (s : ((constantAssociatedFunctor J Y).obj M).obj.obj (op U)) (x : (Y'.V ⨯ U).left) :
    constantAssociatedSectionFunction R Y' N U
      ((constantCrossCoverMap J φ b c).hom.app (op U) s) x =
      c.hom (constantAssociatedSectionFunction R Y M U s ((prod.map b.hom (𝟙 U)).left x)) := by
  simp only [constantAssociatedSectionFunction_eq]
  let U' := Y'.V ⨯ U
  let k := prod.map b.hom (𝟙 U)
  let t := (inclusion J Y K).hom.app (op U) s
  have hinc := congrArg (fun f => f.hom.app (op U) s)
    (crossCoverMap_inclusion J φ b (((C).mapAction H).map c))
  change (inclusion J Y' (((C).mapAction H).obj N)).hom.app (op U)
      ((constantCrossCoverMap J φ b c).hom.app (op U) s) =
    ((C).map c.hom).hom.app (op U') (((C).obj M.V).obj.map k.op t) at hinc
  rw [hinc]
  have hη := congrArg (fun f => f.hom.app (op U') (((C).obj M.V).obj.map k.op t))
    ((η).hom.naturality c.hom)
  have hr := NatTrans.naturality_apply ((η).hom.app M.V).hom k.op t
  rw [show ((η).hom.app N.V).hom.app (op U')
      (((C).map c.hom).hom.app (op U') (((C).obj M.V).obj.map k.op t)) =
    ((L).map c.hom).hom.app (op U') (((η).hom.app M.V).hom.app (op U') (((C).obj M.V).obj.map k.op t))
    from hη]
  refine (congrArg (fun v => id (α := LocallyConstant (Y'.V ⨯ U).left N.V)
    (((L).map c.hom).hom.app (op U') v) x) hr).trans ?_
  rfl

end ConstantNaturality

end Langlands.Shimura.Coefficients
