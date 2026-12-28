import Langlands.Ngo.Hitchin.KernelGluingRestriction
import Langlands.Ngo.Hitchin.KernelGluingValue

/-! # The product description of the stack kernel on affine tests -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin
namespace KernelGluing

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))}
  {t : Spec (.of Ω) ⟶ Spec (.of k)} {J H : CommGroupScheme (family X (Over.mk t)).left}
  (j : J ⟶ H) [Flat J.toGrp.X.hom] [LocallyOfFinitePresentation J.toGrp.X.hom]
  {S : Finset (Over.mk t ⟶ X)} (Q : S → GroupScheme (Spec (.of Ω))) (d : S → FormalDisc X t)
  [∀ x, IsAffineHom ((CommGroupScheme.baseChange (d x).map).obj J).toGrp.X.hom]
  [∀ x, IsAffineHom ((CommGroupScheme.baseChange (d x).map).obj H).toGrp.X.hom]
  [∀ x, Smooth ((CommGroupScheme.baseChange (d x).map).obj J).toGrp.X.hom]
  [∀ x, Smooth ((CommGroupScheme.baseChange (d x).map).obj H).toGrp.X.hom]
  (P : ∀ x, KernelPresentation
    (picardLaw (k := .of Ω) ((CommGroupScheme.baseChange (d x).map).obj J).toGrp)
    (mapGroupOfTwists (k := .of Ω) twistedTorsorStatement
      (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (d x).map).map j))) (Q x))
  (hp : ∀ (A : CommAlgCat.{u} Ω) (x : S), PuncturedIso (d x) A j)
  (A : CommAlgCat.{u} Ω)

/-- Restrict an isomorphism class to the discs and take its local kernel points. -/
def tuple : (picardKernel (Over.mk (projection X (Over.mk t))) j).obj (op (discTest A)) →
    ∀ x : S, discTest A ⟶ (Q x).X :=
  Quotient.lift (fun F x => value j (d x) (P x) A (hp A x) (restrictDisc (d x) A j F))
    (fun _ _ ⟨e⟩ => funext fun x => value_restrict_eq j (d x) (P x) A (hp A x) e)

theorem tuple_mk (F : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A)) (x : S) :
    tuple j Q d P hp A (Quotient.mk _ F) x =
      value j (d x) (P x) A (hp A x) (restrictDisc (d x) A j F) := rfl

theorem tuple_map_mk {B : CommAlgCat.{u} Ω} (f : A ⟶ B)
    (F : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A)) :
    tuple j Q d P hp B ((picardKernel (Over.mk (projection X (Over.mk t))) j).map
        ((algSpec (CommRingCat.of Ω)).map f.op).op (Quotient.mk _ F)) =
      fun x => (algSpec (CommRingCat.of Ω)).map f.op ≫ tuple j Q d P hp A (Quotient.mk _ F) x := by
  refine (congrArg (tuple j Q d P hp B) (picardKernel_map_mk f j F)).trans ?_
  funext x
  rw [tuple_mk, tuple_mk]
  exact value_map j (d x) (P x) A (hp A x) f (hp B x) F

theorem exists_affine_map {B : CommAlgCat.{u} Ω} (g : discTest B ⟶ discTest A) :
    ∃ f : A ⟶ B, (algSpec (CommRingCat.of Ω)).map f.op = g :=
  ⟨(algSpec.fullyFaithful.preimage g).unop, algSpec.fullyFaithful.map_preimage g⟩

theorem tuple_natural (B : CommAlgCat.{u} Ω) (g : discTest B ⟶ discTest A)
    (q : (picardKernel (Over.mk (projection X (Over.mk t))) j).obj (op (discTest A))) :
    tuple j Q d P hp B ((picardKernel (Over.mk (projection X (Over.mk t))) j).map g.op q) =
      fun x => g ≫ tuple j Q d P hp A q x := by
  obtain ⟨f, rfl⟩ := exists_affine_map A g
  exact Quotient.inductionOn q (tuple_map_mk j Q d P hp A f)

theorem tuple_product (R U T : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A))
    (h : IsKernelProduct (Over.mk (projection X (Over.mk t))) j R U T) :
    tuple j Q d P hp A (Quotient.mk _ T) =
      tuple j Q d P hp A (Quotient.mk _ R) * tuple j Q d P hp A (Quotient.mk _ U) :=
  funext fun x => value_mul j (d x) (P x) A (hp A x) R U T h

theorem tuple_reduction (F : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A))
    (x : S) : IsDiscReduction j F (d x) ((P x).incl A (tuple j Q d P hp A (Quotient.mk _ F) x)) := by
  rw [tuple_mk, incl_value]
  exact isDiscReduction_restrict (d x) A j (hp A x) F

section Product

variable {Y : Scheme.{u}} {I : Type u} [Finite I] (G : I → GroupScheme Y)
  {U U' : Over Y} {C C' : Type*}
  (c : C → ∀ i, U ⟶ (G i).X) (hc : Function.Bijective c)

/-- Assemble a bijection with tuples of points into a bijection with product points. -/
def assemble : C ≃ (U ⟶ (GroupScheme.pi G).X) :=
  (Equiv.ofBijective c hc).trans (piPointsEquiv G U).symm.toEquiv

theorem assemble_proj (x : C) (i : I) :
    assemble G c hc x ≫ (Pi.π G i).hom.hom = c x i :=
  piPointsEquiv_symm_π G U (c x) i

theorem assemble_mul (x y z : C) (h : c z = c x * c y) :
    assemble G c hc z = assemble G c hc x * assemble G c hc y :=
  (congrArg (piPointsEquiv G U).symm h).trans (map_mul (piPointsEquiv G U).symm (c x) (c y))

theorem assemble_natural (c' : C' → ∀ i, U' ⟶ (G i).X) (hc' : Function.Bijective c')
    (g : U' ⟶ U) (x : C) (x' : C') (h : c' x' = fun i => g ≫ c x i) :
    assemble G c' hc' x' = g ≫ assemble G c hc x := by
  apply (piPointsEquiv G U').injective
  funext i
  change assemble G c' hc' x' ≫ (Pi.π G i).hom.hom = (g ≫ assemble G c hc x) ≫ (Pi.π G i).hom.hom
  rw [Category.assoc, assemble_proj, assemble_proj, h]

end Product

variable (bij : ∀ A, Function.Bijective (tuple j Q d P hp A))

variable (β : ∀ A : CommAlgCat.{u} Ω,
    (picardKernel (Over.mk (X := Spec (.of Ω)) (projection X (Over.mk t))) j).obj
      (op ((algSpec (CommRingCat.of Ω)).obj (op A))) ≃
    ((algSpec (CommRingCat.of Ω)).obj (op A) ⟶ (GroupScheme.pi Q).X))
  (hβ : ∀ A, β A = assemble Q (tuple j Q d P hp A) (bij A))

include hβ in
theorem product_natural (A B : CommAlgCat.{u} Ω) (g : (algSpec (CommRingCat.of Ω)).obj (op B) ⟶
      (algSpec (CommRingCat.of Ω)).obj (op A))
    (q : (picardKernel (Over.mk (X := Spec (.of Ω)) (projection X (Over.mk t))) j).obj
      (op ((algSpec (CommRingCat.of Ω)).obj (op A)))) :
    β B ((picardKernel (Over.mk (X := Spec (.of Ω)) (projection X (Over.mk t))) j).map g.op q) =
      g ≫ β A q := by
  rw [hβ B, hβ A]
  exact assemble_natural Q (tuple j Q d P hp A) (bij A) (tuple j Q d P hp B) (bij B) g q
    ((picardKernel (Over.mk (projection X (Over.mk t))) j).map g.op q) (tuple_natural j Q d P hp A B g q)

include hβ in
theorem product_mul (A : CommAlgCat.{u} Ω)
    (R U T : picardKernelFiber (Over.mk (X := Spec (.of Ω)) (projection X (Over.mk t))) j
      ((algSpec (CommRingCat.of Ω)).obj (op A)))
    (h : IsKernelProduct (Over.mk (X := Spec (.of Ω)) (projection X (Over.mk t))) j R U T) :
    β A (Quotient.mk _ T) = β A (Quotient.mk _ R) * β A (Quotient.mk _ U) := by
  rw [hβ A]
  exact assemble_mul Q (tuple j Q d P hp A) (bij A) (Quotient.mk _ R) (Quotient.mk _ U) (Quotient.mk _ T)
    (tuple_product j Q d P hp A R U T h)

include hβ in
theorem product_reduction (A : CommAlgCat.{u} Ω)
    (F : picardKernelFiber (Over.mk (X := Spec (.of Ω)) (projection X (Over.mk t))) j
      ((algSpec (CommRingCat.of Ω)).obj (op A))) (x : S) :
    IsDiscReduction j F (d x) ((P x).incl A (β A (Quotient.mk _ F) ≫ (Pi.π Q x).hom.hom)) := by
  rw [hβ A]
  have e := assemble_proj Q (tuple j Q d P hp A) (bij A) (Quotient.mk _ F) x
  exact Eq.mpr (congrArg (fun z : discTest A ⟶ (Q x).X => IsDiscReduction j F (d x) ((P x).incl A z)) e)
    (tuple_reduction j Q d P hp A F x)

variable [IsAlgClosed Ω] [LocallyOfFiniteType X.hom]
  [SmoothOfRelativeDimension 1 (Over.mk (projection X (Over.mk t))).hom]
  [IsSeparated (Over.mk (projection X (Over.mk t))).hom]
  [IsAffineHom J.toGrp.X.hom] [IsAffineHom H.toGrp.X.hom]
  (V : (family X (Over.mk t)).left.Opens) (hV : IsIso ((CommGroupScheme.baseChange V.ι).map j))
  (hS : ∀ x, x ∈ S ↔ mark X x (IsLocalRing.closedPoint Ω) ∉ V) (hd : ∀ x, (d x).point = x.val.left)

include hV hS hd in
/-- The gluing equivalence gives both uniqueness and existence for tuples of local points. -/
theorem tuple_bijective : Function.Bijective (tuple j Q d P hp A) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b fun F F' h => ?_
    apply Quotient.sound
    apply iso_of_restrict j V hV S hS d hd A F F'
    exact fun x => (value_eq_iff j (d x) (P x) A (hp A x) _ _).mp (congrFun h x)
  · intro z
    choose M hM using fun x => value_surjective j (d x) (P x) A (hp A x) (z x)
    obtain ⟨F, hF⟩ := exists_restrict j V hV S hS d hd A M
    refine ⟨Quotient.mk _ F, funext fun x => ?_⟩
    exact ((value_eq_iff j (d x) (P x) A (hp A x) _ _).mpr (hF x)).trans (hM x)

end KernelGluing

open KernelGluing

/-- Ngô, §4.9.1 on affine tests, using canonical frames and gluing of kernel pairs. -/
theorem picardDiscAffineReductionStatement : PicardDiscAffineReductionStatement.{u} := by
  intro k _ X _ _ Ω _ _ t J H j _ _ _ _ V hV S hS Q d hd _ _ _ _ P
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : SmoothOfRelativeDimension 1 (Over.mk (projection X (Over.mk t))).hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback t X.hom).flip inferInstance
  have : IsSeparated (Over.mk (projection X (Over.mk t))).hom :=
    inferInstanceAs (IsSeparated (pullback.fst t X.hom))
  have hp : ∀ (A : CommAlgCat.{u} Ω) (x : S), PuncturedIso (d x) A j :=
    fun A => puncturedIso_all j V S hS A d hd hV
  have bij := fun A => tuple_bijective j Q d P hp A V hV hS hd
  let β := fun A => assemble Q (tuple j Q d P hp A) (bij A)
  exact ⟨β, product_natural j Q d P hp bij β (fun _ => rfl),
    product_mul j Q d P hp bij β (fun _ => rfl), product_reduction j Q d P hp bij β (fun _ => rfl)⟩

end Langlands.Ngo.Hitchin
