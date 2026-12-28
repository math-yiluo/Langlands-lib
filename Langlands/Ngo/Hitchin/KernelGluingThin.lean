import Langlands.Ngo.Hitchin.PicardKernel
import Langlands.GroupScheme.TorsorTwistDescent
import Langlands.GroupScheme.TrivialTorsor
import Langlands.AbelianScheme.KernelBaseChange

/-! # Pairs over a base where the comparison homomorphism is an isomorphism -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin.KernelGluing

section Orbit
variable {S : Scheme.{u}} {G : GroupScheme S} {Z : Over S} [ModObj G.X Z]

/-- The orbit map `g ↦ g • z` of a point `z`. -/
def orbit (z : 𝟙_ (Over S) ⟶ Z) : G.X ⟶ Z := (𝟙 G.X) • (toUnit G.X ≫ z)

lemma comp_orbit (z : 𝟙_ (Over S) ⟶ Z) {W : Over S} (g : W ⟶ G.X) :
    g ≫ orbit z = g • (toUnit W ≫ z) := by
  rw [orbit, ModObj.comp_smul, Category.comp_id, ← Category.assoc, comp_toUnit]

variable (z : 𝟙_ (Over S) ⟶ Z) [IsIso (orbit (G := G) z)]

lemma inv_orbit_equivariant {W : Over S} (g : W ⟶ G.X) (y : W ⟶ Z) :
    (g • y) ≫ inv (orbit (G := G) z) = g * (y ≫ inv (orbit (G := G) z)) := by
  apply (cancel_mono (orbit (G := G) z)).mp
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, comp_orbit, mul_smul,
    ← comp_orbit, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

variable [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

include z in
/-- The equivariant map of a pair, as a map to the trivial torsor. -/
def toTrivial (A : QuotientObject G Z) :
    letI := (trivial G).action
    A.P.EquivariantMap (trivial G).X :=
  letI := (trivial G).action
  { hom := A.a.hom ≫ inv (orbit (G := G) z)
    equivariant := fun g x => by
      rw [← Category.assoc, A.a.equivariant]
      exact (inv_orbit_equivariant z g (x ≫ A.a.hom)).trans (by rw [Category.assoc]; rfl) }

include z in
/-- When the orbit map of a point is invertible, so is every equivariant map. -/
theorem isIso_a (A : QuotientObject G Z) : IsIso A.a.hom := by
  let := (trivial G).action
  have := (toTrivial z A).isIso
  have e : A.a.hom = (toTrivial z A).hom ≫ orbit (G := G) z := by
    change A.a.hom = (A.a.hom ≫ inv (orbit (G := G) z)) ≫ orbit z
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [e]
  infer_instance

include z in
/-- Pairs have at most one arrow between them. -/
theorem hom_subsingleton (A B : QuotientObject G Z) : Subsingleton (A ⟶ B) := by
  have := isIso_a z B
  constructor
  intro f g
  apply QuotientObject.Hom.ext
  apply FppfTorsor.Hom.ext
  apply Iso.ext
  apply (cancel_mono B.a.hom).mp
  exact f.comm.trans g.comm.symm

/-- The equivariant map comparing two pairs. -/
def comparison (A B : QuotientObject G Z) : A.P.EquivariantMap B.P.X where
  hom := by have := isIso_a z B; exact A.a.hom ≫ inv B.a.hom
  equivariant g x := by
    have := isIso_a z B
    apply (cancel_mono B.a.hom).mp
    change ((g • x) ≫ A.a.hom ≫ inv B.a.hom) ≫ B.a.hom =
      (g • (x ≫ A.a.hom ≫ inv B.a.hom)) ≫ B.a.hom
    rw [B.a.equivariant]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact A.a.equivariant g x

/-- Any two pairs are isomorphic. -/
def isoOfIsIso (A B : QuotientObject G Z) : A ≅ B :=
  (Groupoid.isoEquivHom A B).symm
    ⟨(comparison z A B).toHom, by
      have := isIso_a z B
      change (A.a.hom ≫ inv B.a.hom) ≫ B.a.hom = A.a.hom
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

end Orbit

section Kernel
variable {B : Scheme.{u}} (Y : Over B) {J K : CommGroupScheme Y.left} (j : J ⟶ K)
  {T : Scheme.{u}} (b : T ⟶ Y.left)

/-- The orbit map of the unit for the translation action is the base change of `j`. -/
theorem orbit_one :
    letI := kernelAction Y j
    letI := TwistBaseChange.action b J.toGrp K.X
    orbit (G := (GroupScheme.baseChange b).obj J.toGrp) (Z := (Over.pullback b).obj K.X)
        (1 : 𝟙_ (Over T) ⟶ ((GroupScheme.baseChange b).obj K.toGrp).X) =
      (Over.pullback b).map (CommGroupScheme.groupHom j).hom.hom := by
  let := kernelAction Y j
  let := TwistBaseChange.action b J.toGrp K.X
  have h : ∀ {W : Over T} (g : W ⟶ ((GroupScheme.baseChange b).obj J.toGrp).X),
      g ≫ orbit (G := (GroupScheme.baseChange b).obj J.toGrp) (Z := (Over.pullback b).obj K.X)
        (1 : 𝟙_ (Over T) ⟶ ((GroupScheme.baseChange b).obj K.toGrp).X) =
        g ≫ (Over.pullback b).map (CommGroupScheme.groupHom j).hom.hom := by
    intro W g
    apply (TwistBaseChange.point b K.X W).injective
    have h1 : TwistBaseChange.point b K.X W
        (1 : W ⟶ ((GroupScheme.baseChange b).obj K.toGrp).X) = 1 :=
      (baseChangePointsEquiv b K.toGrp W).map_one
    rw [comp_orbit, MonObj.comp_one, TwistBaseChange.point_smul, kernelAction_apply, h1, mul_one,
      TwistBaseChange.point_map]
  simpa only [Category.id_comp] using h (𝟙 _)

end Kernel

section Fiber

/-- Base change preserves flatness of a group scheme. -/
scoped instance flat_baseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [Flat G.X.hom] : Flat ((GroupScheme.baseChange b).obj G).X.hom :=
  inferInstanceAs (Flat (pullback.snd G.X.hom b))

/-- Base change preserves local finite presentation of a group scheme. -/
scoped instance lfp_baseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [LocallyOfFinitePresentation G.X.hom] :
    LocallyOfFinitePresentation ((GroupScheme.baseChange b).obj G).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom b))

attribute [local instance] TwistBaseChange.action

variable {B : Scheme.{u}} (Y : Over B) {J K : CommGroupScheme Y.left} (j : J ⟶ K)

/-- An isomorphism of commutative group schemes has an invertible underlying morphism. -/
theorem isIso_pullback_map {T : Scheme.{u}} (b : T ⟶ Y.left)
    (hb : IsIso ((CommGroupScheme.baseChange b).map j)) :
    IsIso ((Over.pullback b).map (CommGroupScheme.groupHom j).hom.hom) := by
  let i := inv ((CommGroupScheme.baseChange b).map j)
  refine ⟨(CommGroupScheme.groupHom i).hom.hom, ?_, ?_⟩
  · exact congrArg (fun f => (CommGroupScheme.groupHom f).hom.hom)
      (IsIso.hom_inv_id ((CommGroupScheme.baseChange b).map j))
  · exact congrArg (fun f => (CommGroupScheme.groupHom f).hom.hom)
      (IsIso.inv_hom_id ((CommGroupScheme.baseChange b).map j))

/-- Invertibility after pullback persists after further pullback. -/
theorem isIso_pullback_map_comp {T T' : Scheme.{u}} (b : T ⟶ Y.left) (h : T' ⟶ T)
    {M N : Over Y.left} (f : M ⟶ N) (hf : IsIso ((Over.pullback b).map f)) :
    IsIso ((Over.pullback (h ≫ b)).map f) :=
  (NatIso.isIso_map_iff (Over.pullbackComp h b) f).mpr (by
    change IsIso ((Over.pullback h).map ((Over.pullback b).map f))
    infer_instance)

/-- At the base, the orbit map of the unit for the translation action is `j`. -/
theorem orbit_one_base :
    letI := kernelAction Y j
    orbit (G := J.toGrp) (Z := K.X) (1 : 𝟙_ (Over Y.left) ⟶ K.X) =
      (CommGroupScheme.groupHom j).hom.hom := by
  let := kernelAction Y j
  have h : ∀ {W : Over Y.left} (g : W ⟶ J.X),
      g ≫ orbit (G := J.toGrp) (Z := K.X) (1 : 𝟙_ (Over Y.left) ⟶ K.X) =
        g ≫ (CommGroupScheme.groupHom j).hom.hom := by
    intro W g
    rw [comp_orbit, MonObj.comp_one, kernelAction_apply, mul_one]
  simpa only [Category.id_comp] using h (𝟙 _)

end Fiber

section Pullback
variable {S T : Scheme.{u}} (b : T ⟶ S) {G : GroupScheme S} {Z : Over S} [ModObj G.X Z]
  (z : 𝟙_ (Over S) ⟶ Z)

/-- The pullback of a point along a change of base. -/
def pullbackPoint : 𝟙_ (Over T) ⟶ (Over.pullback b).obj Z :=
  (TwistBaseChange.point b Z (𝟙_ (Over T))).symm (toUnit _ ≫ z)

/-- The orbit map of the pulled-back point is the pullback of the orbit map. -/
theorem orbit_pullbackPoint :
    letI := TwistBaseChange.action b G Z
    orbit (G := (GroupScheme.baseChange b).obj G) (pullbackPoint b z) =
      (Over.pullback b).map (orbit (G := G) z) := by
  let := TwistBaseChange.action b G Z
  have h : ∀ {W : Over T} (g : W ⟶ ((GroupScheme.baseChange b).obj G).X),
      g ≫ orbit (G := (GroupScheme.baseChange b).obj G) (pullbackPoint b z) =
        g ≫ (Over.pullback b).map (orbit (G := G) z) := by
    intro W g
    apply (TwistBaseChange.point b Z W).injective
    have h1 : TwistBaseChange.point b Z W (toUnit W ≫ pullbackPoint b z) =
        toUnit _ ≫ z := by
      rw [TwistBaseChange.point, Adjunction.homEquiv_naturality_left_symm]
      change (Over.map b).map (toUnit W) ≫ (TwistBaseChange.point b Z (𝟙_ (Over T)))
        ((TwistBaseChange.point b Z (𝟙_ (Over T))).symm (toUnit _ ≫ z)) = _
      rw [Equiv.apply_symm_apply, ← Category.assoc, comp_toUnit]
    rw [comp_orbit, TwistBaseChange.point_smul, h1, ← comp_orbit, TwistBaseChange.point_map]
  simpa only [Category.id_comp] using h (𝟙 _)

end Pullback

section Thin
variable {S : Scheme.{u}} {G : GroupScheme S} {Z : Over S} [ModObj G.X Z]
  (z : 𝟙_ (Over S) ⟶ Z) [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] (W : Over S)
  (hW : IsIso ((Over.pullback W.hom).map (orbit (G := G) z)))

attribute [local instance] TwistBaseChange.action

omit [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
include hW in
/-- Invertibility of the orbit map after pulling back to a test. -/
lemma isIso_orbit_fiber :
    IsIso (orbit (G := (GroupScheme.baseChange W.hom).obj G) (pullbackPoint W.hom z)) := by
  rw [orbit_pullbackPoint]
  exact hW

include hW in
/-- Over a base where the orbit map is invertible, the map of every pair is invertible. -/
theorem fiber_isIso_a (A : QuotientObject.Fiber G Z W) : IsIso A.a.hom := by
  have := isIso_orbit_fiber z W hW
  exact isIso_a (pullbackPoint W.hom z) A

include hW in
/-- Over a base where the orbit map is invertible, pairs have at most one arrow
between them. -/
theorem fiber_subsingleton (A A' : QuotientObject.Fiber G Z W) : Subsingleton (A ⟶ A') := by
  have := isIso_orbit_fiber z W hW
  exact hom_subsingleton (pullbackPoint W.hom z) A A'

include hW in
/-- Over a base where the orbit map is invertible, any two pairs are isomorphic. -/
def fiberIso (A A' : QuotientObject.Fiber G Z W) : A ≅ A' := by
  have := isIso_orbit_fiber z W hW
  exact isoOfIsIso (pullbackPoint W.hom z) A A'

end Thin

end Langlands.Ngo.Hitchin.KernelGluing
