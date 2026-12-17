import Langlands.Ngo.Hitchin.Picard
import Langlands.GroupScheme.TorsorQuotientRestriction
import Langlands.GroupScheme.TorsorProductMaps
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Topology.KrullDimension

/-! # The kernel defining the global defect in Ngô §4.9.1 -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj ENat
open Langlands.GroupScheme Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

section Quotient
variable {Y : Scheme.{u}} (G : GroupScheme Y) (Z : Over Y) [ModObj G.X Z]

/-- Isomorphism classes of torsors with an equivariant map on the big site. -/
def quotientClasses : Presheaf Y where
  obj U := Quotient (isIsomorphicSetoid (FppfTorsor.QuotientObject.Fiber G Z U.unop))
  map f := ↾(Quotient.map (FppfTorsor.QuotientObject.reindex G Z f.unop).obj
    (fun _ _ ⟨i⟩ => ⟨(FppfTorsor.QuotientObject.reindex G Z f.unop).mapIso i⟩))
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro q
    refine Quotient.inductionOn q fun R => ?_
    exact Quotient.sound ⟨(FppfTorsor.QuotientObject.reindexId G Z U.unop).app R⟩
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro q
    refine Quotient.inductionOn q fun R => ?_
    exact Quotient.sound ⟨((FppfTorsor.QuotientObject.reindexComp G Z g.unop f.unop).app R).symm⟩

end Quotient

variable {B : Scheme.{u}} (X : Over B) {J K : CommGroupScheme X.left} (j : J ⟶ K)

/-- Translation on the larger group through the comparison homomorphism. -/
abbrev kernelAction : ModObj J.X K.X :=
  letI := ModObj.regular K.X
  Mod.scalarRestriction (CommGroupScheme.groupHom j).hom.hom K.X

theorem kernelAction_apply {U : Over X.left} (g : U ⟶ J.X) (y : U ⟶ K.X) :
    letI := kernelAction X j
    g • y = (g ≫ (CommGroupScheme.groupHom j).hom.hom) * y := by
  change lift g y ≫ ((CommGroupScheme.groupHom j).hom.hom ▷ K.X) ≫ _ =
    lift _ _ ≫ _
  rw [lift_whiskerRight_assoc]
  rfl

/-- A torsor together with a trivialization after extension of structure group. -/
abbrev picardKernelFiber (T : Over B) :=
  letI := kernelAction X j
  FppfTorsor.QuotientObject.Fiber J.toGrp K.X (family X T)

/-- The presheaf of classes of objects of the kernel of the Picard map. -/
abbrev picardKernel : Presheaf B :=
  letI := kernelAction X j
  (Over.pullback X.hom).op ⋙ quotientClasses J.toGrp K.X

/-- A product of two reductions uses the contracted product of their torsors
and multiplication of their trivializations. -/
def IsKernelProduct {T : Over B} (R S Q : picardKernelFiber X j T) : Prop :=
  letI := kernelAction X j
  letI := FppfTorsor.TwistBaseChange.action (family X T).hom J.toGrp K.X
  ∃ (D : FppfTorsor.ContractedProduct R.P S.P) (i : D.Q ⟶ Q.P),
    ∀ (U : Over (family X T).left) (r : U ⟶ R.P.X) (s : U ⟶ S.P.X),
      lift r s ≫ D.q ≫ i.iso.hom ≫ Q.a.hom =
        (show U ⟶ ((CommGroupScheme.baseChange (family X T).hom).obj K).X from r ≫ R.a.hom) *
          (show U ⟶ ((CommGroupScheme.baseChange (family X T).hom).obj K).X from s ≫ S.a.hom)

/-- The point associated to a class by a given scheme representation. -/
def kernelValue {T P : Over B}
    (e : picardKernel X j ≅ (schemeYoneda B).obj P) (R : picardKernelFiber X j T) : T ⟶ P :=
  (e.hom.app (op T) (Quotient.mk _ R)).down

/-- An affine finite type group scheme representing the kernel, with
multiplication given by the product of reductions. -/
structure PicardKernelRepresentation where
  group : CommGroupScheme B
  affine : IsAffineHom group.X.hom
  finiteType : LocallyOfFiniteType group.X.hom
  represents : picardKernel X j ≅ (schemeYoneda B).obj group.X
  thin : ∀ (T : Over B) (R S : picardKernelFiber X j T), Subsingleton (R ⟶ S)
  product : ∀ (T : Over B) (R S : picardKernelFiber X j T),
    ∃ Q : picardKernelFiber X j T, IsKernelProduct X j R S Q ∧
      kernelValue X j represents Q = kernelValue X j represents R * kernelValue X j represents S

namespace PicardKernelRepresentation
variable {X j} (E F : PicardKernelRepresentation X j)

/-- Classification of reductions by points of the kernel. -/
def point {T : Over B} (R : picardKernelFiber X j T) : T ⟶ E.group.X :=
  kernelValue X j E.represents R

theorem point_eq_iff {T : Over B} (R S : picardKernelFiber X j T) :
    E.point R = E.point S ↔ IsIsomorphic R S := by
  change ((E.represents.app (op T)).toEquiv.trans Equiv.ulift) (Quotient.mk _ R) =
    ((E.represents.app (op T)).toEquiv.trans Equiv.ulift) (Quotient.mk _ S) ↔ _
  rw [Equiv.apply_eq_iff_eq]
  exact ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem point_surjective (T : Over B) : Function.Surjective (E.point (T := T)) := by
  intro p
  obtain ⟨q, hq⟩ := ((E.represents.app (op T)).toEquiv.trans Equiv.ulift).surjective p
  obtain ⟨R, rfl⟩ := Quotient.exists_rep q
  exact ⟨R, hq⟩

/-- The underlying scheme is determined by the presheaf of reductions. -/
def comparison : E.group.X ≅ F.group.X :=
  (schemeYoneda B).preimageIso (E.represents.symm ≪≫ F.represents)

theorem dimension_eq :
    topologicalKrullDim E.group.X.left = topologicalKrullDim F.group.X.left := by
  let i := (Over.forget B).mapIso (E.comparison F)
  exact (Scheme.homeoOfIso i).isHomeomorph.topologicalKrullDim_eq _

end PicardKernelRepresentation

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {J K : CommGroupScheme X.left} {j : J ⟶ K}

/-- The natural number giving the Krull dimension of a geometric kernel. -/
def HasGlobalDefect (X : Over (Spec (CommRingCat.of k))) {J K : CommGroupScheme X.left}
    (j : J ⟶ K) (d : ℕ) : Prop :=
  ∃ E : PicardKernelRepresentation X j, topologicalKrullDim E.group.X.left = (d : WithBot ℕ∞)

theorem HasGlobalDefect.unique {d d' : ℕ} (h : HasGlobalDefect X j d)
    (h' : HasGlobalDefect X j d') : d = d' := by
  obtain ⟨E, hE⟩ := h
  obtain ⟨F, hF⟩ := h'
  have e := E.dimension_eq F
  rw [hE, hF] at e
  exact_mod_cast e

/-- Numerical form of the defect when the kernel has a finite dimension. -/
def globalDefect (X : Over (Spec (CommRingCat.of k))) {J K : CommGroupScheme X.left}
    (j : J ⟶ K) (h : ∃ d, HasGlobalDefect X j d) : ℕ := h.choose

theorem globalDefect_eq_iff (h : ∃ d, HasGlobalDefect X j d) (d : ℕ) :
    globalDefect X j h = d ↔ HasGlobalDefect X j d :=
  ⟨fun e => e ▸ (show HasGlobalDefect X j (globalDefect X j h) from h.choose_spec),
    fun hd => h.choose_spec.unique hd⟩

end Langlands.Ngo.Hitchin
