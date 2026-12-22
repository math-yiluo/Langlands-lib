import Langlands.Ngo.Hitchin.CameralPicardDefect

/-! # Local reductions of objects of the stack kernel -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin

section Reduction
variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))}
  {t : Spec (.of Ω) ⟶ Spec (.of k)}

/-- The affine test scheme of an algebra over the geometric field. -/
abbrev discTest (A : CommAlgCat.{u} Ω) : Over (Spec (.of Ω)) :=
  (algSpec (CommRingCat.of Ω)).obj (op A)

lemma FormalDisc.familyMap_condition (d : FormalDisc X t) (A : CommAlgCat.{u} Ω) :
    Spec.map (CommRingCat.ofHom (PowerSeries.C (R := A))) ≫ (discTest A).hom =
      ((discSpec (k := CommRingCat.of Ω) A).hom ≫ d.map) ≫ projection X (Over.mk t) := by
  rw [Category.assoc, d.over, algSpec_obj_hom, algSpec_obj_hom, ← Spec.map_comp,
    ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change PowerSeries.C (algebraMap Ω A a) =
    PowerSeries.map (algebraMap Ω A) (PowerSeries.C (R := Ω) a)
  rw [PowerSeries.map_C]

/-- The power series disc with coefficients in `A`, mapped into the family of
geometric curves over `Spec A`: constants give the map to `Spec A`, and the
coefficient extension of `d` gives the map to `X_Ω`. -/
def FormalDisc.familyMap (d : FormalDisc X t) (A : CommAlgCat.{u} Ω) :
    (discSpec (k := CommRingCat.of Ω) A).left ⟶
      (family (Over.mk (projection X (Over.mk t))) (discTest A)).left :=
  pullback.lift (Spec.map (CommRingCat.ofHom (PowerSeries.C (R := A))))
    ((discSpec (k := CommRingCat.of Ω) A).hom ≫ d.map) (d.familyMap_condition A)

@[reassoc (attr := simp)] lemma FormalDisc.familyMap_snd (d : FormalDisc X t)
    (A : CommAlgCat.{u} Ω) :
    d.familyMap A ≫ (family (Over.mk (projection X (Over.mk t))) (discTest A)).hom =
      (discSpec (k := CommRingCat.of Ω) A).hom ≫ d.map :=
  pullback.lift_snd _ _ _

/-- The two descriptions of the group on the disc with coefficients in `A`:
base change of the local group, and restriction of the group on the family. -/
def FormalDisc.groupComparison (d : FormalDisc X t) (A : CommAlgCat.{u} Ω)
    (J : GroupScheme (family X (Over.mk t)).left) :
    discGroup (k := CommRingCat.of Ω) ((GroupScheme.baseChange d.map).obj J) A ≅
      (GroupScheme.baseChange (d.familyMap A)).obj
        ((GroupScheme.baseChange (family (Over.mk (projection X (Over.mk t))) (discTest A)).hom).obj J) :=
  Descent.pullbackComparison d.map (discSpec (k := CommRingCat.of Ω) A).hom
      ((discSpec (k := CommRingCat.of Ω) A).hom ≫ d.map) rfl J ≪≫
    (Descent.pullbackComparison (family (Over.mk (projection X (Over.mk t))) (discTest A)).hom
      (d.familyMap A) ((discSpec (k := CommRingCat.of Ω) A).hom ≫ d.map)
      (d.familyMap_snd A) J).symm

variable {J H : CommGroupScheme (family X (Over.mk t)).left} (j : J ⟶ H)

/-- The framed class `c` on the disc `d` is the local reduction of the global
reduction `F`: it is represented by a framed torsor mapping equivariantly to the
restriction of `F` to the disc, such that the equivariant map of `F` sends the
frame to the unit of `H`. -/
def IsDiscReduction {A : CommAlgCat.{u} Ω}
    (F : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A)) (d : FormalDisc X t)
    (c : Grassmannian (k := CommRingCat.of Ω) ((GroupScheme.baseChange d.map).obj J.toGrp) A) :
    Prop :=
  letI := kernelAction (Over.mk (projection X (Over.mk t))) j
  letI := FppfTorsor.TwistBaseChange.action
    (family (Over.mk (projection X (Over.mk t))) (discTest A)).hom J.toGrp H.X
  ∃ (y : Framed (k := CommRingCat.of Ω) ((GroupScheme.baseChange d.map).obj J.toGrp) A)
    (a : FppfTorsor.Along (d.groupComparison A J.toGrp).hom y.P
      (F.P.pullback (d.familyMap A))),
    Quotient.mk _ y = c ∧
      y.frame.left ≫ a.hom.left ≫ pullback.fst F.P.X.hom (d.familyMap A) ≫
          F.a.hom.left ≫
          pullback.fst H.toGrp.X.hom (family (Over.mk (projection X (Over.mk t))) (discTest A)).hom =
        (puncture (k := CommRingCat.of Ω) A).left ≫
          (discSpec (k := CommRingCat.of Ω) A).hom ≫ d.map ≫
          (η[H.toGrp.X] : 𝟙_ (Over (family X (Over.mk t)).left) ⟶ H.toGrp.X).left

/-- The product description of the stack kernel together with its identification
with the local kernels: for chosen discs `d x` at the points `x` of `S` and chosen
presentations `P x` of the local kernels, there is a representation of the stack
kernel by `∏ₓ Q x` whose `x`-component, on every affine test `Spec A`, is the class
of the local reduction of the global object at `d x`. -/
def HasPicardDiscReduction : Prop :=
  ∀ (_ : IsAffineHom J.toGrp.X.hom) (_ : IsAffineHom H.toGrp.X.hom)
    (_ : Smooth J.toGrp.X.hom) (_ : Smooth H.toGrp.X.hom)
    (V : (family X (Over.mk t)).left.Opens), IsIso ((CommGroupScheme.baseChange V.ι).map j) →
    ∀ (S : Finset (Over.mk t ⟶ X)), (∀ x, x ∈ S ↔ mark X x (IsLocalRing.closedPoint Ω) ∉ V) →
    ∀ (Q : S → GroupScheme (Spec (.of Ω))) (d : S → FormalDisc X t),
      (∀ x, (d x).point = x.val.left) →
      ∀ (_ : ∀ x, IsAffineHom ((CommGroupScheme.baseChange (d x).map).obj J).toGrp.X.hom)
        (_ : ∀ x, IsAffineHom ((CommGroupScheme.baseChange (d x).map).obj H).toGrp.X.hom)
        (_ : ∀ x, Smooth ((CommGroupScheme.baseChange (d x).map).obj J).toGrp.X.hom)
        (_ : ∀ x, Smooth ((CommGroupScheme.baseChange (d x).map).obj H).toGrp.X.hom)
        (P : ∀ x, KernelPresentation
          (picardLaw (k := .of Ω) ((CommGroupScheme.baseChange (d x).map).obj J).toGrp)
          (mapGroupOfTwists (k := .of Ω) twistedTorsorStatement
            (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (d x).map).map j))) (Q x)),
      ∃ (R : PicardKernelRepresentation (Over.mk (projection X (Over.mk t))) j)
        (e : R.group.toGrp ≅ GroupScheme.pi Q),
        ∀ (A : CommAlgCat.{u} Ω) (F : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A))
          (x : S), IsDiscReduction j F (d x)
            ((P x).incl A (R.point F ≫ e.hom.hom.hom ≫ (Pi.π Q x).hom.hom))

end Reduction

/-- The product description with the identification of each factor with the local
reduction at the corresponding disc, in the setting of `PicardDiscProductStatement`. -/
def PicardDiscReductionStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom]
    [IsSeparated X.hom] (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (t : Spec (.of Ω) ⟶ Spec (.of k)) {J H : CommGroupScheme (family X (Over.mk t)).left}
    (j : J ⟶ H), HasPicardDiscReduction j

end Langlands.Ngo.Hitchin
