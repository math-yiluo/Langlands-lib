import Langlands.AbelianScheme.SemistablePicardZeroAlgebraicSpaceStatement
import Langlands.AbelianScheme.SemistablePicardZeroSeparatedStatement
import Langlands.AbelianScheme.SemistablePicardSmoothSpace
import Langlands.AlgebraicGeometry.Picard.SmoothFieldPicardRestriction
import Langlands.AlgebraicGeometry.AlgebraicSpace.SmoothGroupFibreIdentityProof
import Langlands.AlgebraicGeometry.AlgebraicSpace.OpenSubspaceGeometry

/-! # Assembly of the semistable Picard identity algebraic space -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.Picard
open Langlands.GroupScheme.RelativeIdentityComponent
open Langlands.GroupScheme.IdentityComponent
open Langlands.GroupScheme.FiniteEtaleImage (liftOver liftOver_fac)

section Subgroup

variable {S : Scheme.{u}} {G : (Over S)ᵒᵖ ⥤ GrpCat.{u + 1}}
variable (A : Subfunctor (G ⋙ forget GrpCat))
variable (J : ∀ T : (Over S)ᵒᵖ, Subgroup (G.obj T))
variable (hJ : ∀ T, A.obj T = (J T : Set (G.obj T)))
variable (hComm : ∀ T, ∀ x y : G.obj T, x * y = y * x)

@[instance_reducible]
private def subgroupCommGroup (T : (Over S)ᵒᵖ) : CommGroup (J T) :=
  { (inferInstance : Group (J T)) with
    mul_comm := fun x y => Subtype.ext (hComm T x.val y.val) }

private def subgroupPresheaf : (Over S)ᵒᵖ ⥤ CommGrpCat.{u + 1} := by
  letI (T : (Over S)ᵒᵖ) : CommGroup (J T) := subgroupCommGroup J hComm T
  refine { obj := fun T => CommGrpCat.of (J T), map := ?_, map_id := ?_, map_comp := ?_ }
  · intro T U g
    exact CommGrpCat.ofHom
      { toFun := fun x => ⟨G.map g x.val, by
          change G.map g x.val ∈ (J U : Set (G.obj U))
          rw [← hJ U]
          have hx : x.val ∈ A.obj T := (hJ T).symm ▸ x.property
          exact A.map g hx⟩
        map_one' := Subtype.ext (map_one (G.map g).hom)
        map_mul' := fun x y => Subtype.ext (map_mul (G.map g).hom x.val y.val) }
  · intro T
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (G.map_id T) x.val
  · intro T U W g h
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (G.map_comp g h) x.val

private def subgroupValueEquiv (T : (Over S)ᵒᵖ) : (J T : Type (u + 1)) ≃ A.toFunctor.obj T where
  toFun x := ⟨x.val, by
    change x.val ∈ A.obj T
    rw [hJ T]
    exact x.property⟩
  invFun x := ⟨x.val, by
    change x.val ∈ (J T : Set (G.obj T))
    rw [← hJ T]
    exact x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private def subgroupPresheafIso :
    subgroupPresheaf A J hJ hComm ⋙ forget CommGrpCat ≅ A.toFunctor :=
  NatIso.ofComponents (fun T => (subgroupValueEquiv A J hJ T).toIso) (by
    intro T U g
    ext x
    exact Subtype.ext rfl)

end Subgroup

section Connected

variable {S X : Scheme.{u}} {f : X ⟶ S}
variable {A : Subfunctor (picardFunctor f).obj}
variable (hA : IsPicardFibreIdentity f A)
variable {K : Type u} [Field K] (t : Spec (.of K) ⟶ S) {Q : Over (Spec (.of K))}
variable (r : ((restrictPresheaf t).obj (picardFunctor f).obj).RepresentableBy Q)
variable [Smooth Q.hom]

private def fieldIdentityRepresentation :
    ((restrictPresheaf t).obj A.toFunctor).RepresentableBy
      (fieldIdentityOver (representedGroup (G := picardFunctorGrp f) t r)) := by
  let H := representedGroup (G := picardFunctorGrp f) t r
  let : GrpObj Q := H.grp
  let i := fieldIdentityInclusion H
  have hUnit :
      (r.homEquiv.symm (1 : (picardFunctorGrp f).obj (op ((Over.map t).obj
        (Over.mk (𝟙 (Spec (.of K)))))))).left (IsLocalRing.closedPoint K) = identityPoint H := by
    calc
      _ = (1 : 𝟙_ (Over (Spec (.of K))) ⟶ Q).left (IsLocalRing.closedPoint K) :=
        congrArg (fun (v : Over.mk (𝟙 (Spec (.of K))) ⟶ Q) =>
          v.left (IsLocalRing.closedPoint K))
          (representedGroup_homEquiv_symm_one (G := picardFunctorGrp f) t r _)
      _ = _ := by rw [Hom.one_def, toUnit_unit, Category.id_comp]; rfl
  have hFactor {U : Over (Spec (.of K))} (x : U ⟶ Q) :
      r.homEquiv x ∈ A.obj (op ((Over.map t).obj U)) ↔ Set.range x.left ⊆ Set.range i.left := by
    rw [hA K t Q r inferInstance U x, hUnit, range_fieldIdentityInclusion]
  let value {U : Over (Spec (.of K))} (x : U ⟶ fieldIdentityOver H) :
        ((restrictPresheaf t).obj A.toFunctor).obj (op U) :=
    ⟨r.homEquiv (x ≫ i), (hFactor _).mpr (by rintro _ ⟨y, rfl⟩; exact ⟨x.left y, rfl⟩)⟩
  have : Mono i := Over.mono_of_mono_left i
  refine ⟨fun {U} => Equiv.ofBijective value ⟨?_, ?_⟩, ?_⟩
  · intro x y he
    exact (cancel_mono i).mp (r.homEquiv.injective (congrArg Subtype.val he))
  · intro x
    let b := r.homEquiv.symm x.val
    have hb : r.homEquiv b = x.val := Equiv.apply_symm_apply _ _
    have h := (hFactor b).mp (hb.symm ▸ x.property)
    refine ⟨liftOver i b h, Subtype.ext ?_⟩
    change r.homEquiv (liftOver i b h ≫ i) = x.val
    rwa [liftOver_fac]
  · intro U W g x
    apply Subtype.ext
    change r.homEquiv ((g ≫ x) ≫ i) =
      ((restrictPresheaf t).obj (picardFunctor f).obj).map g.op (r.homEquiv (x ≫ i))
    rw [Category.assoc, r.homEquiv_comp]

end Connected

/-- The open identity component is a smooth finite-type group algebraic space once its
diagonal is known to be closed. -/
theorem semistablePicardZeroAlgebraicSpace_of_separated
    (hSeparated : SemistablePicardZeroSeparatedStatement.{u}) :
    SemistablePicardZeroAlgebraicSpaceStatement.{u} := by
  intro V _ _ _ X f hf
  let S := Spec (CommRingCat.of V)
  let G := picardFunctorGrp f
  have : IsProper f := hf.1
  obtain ⟨hDiag, U, a, ha, hs, hsm⟩ := semistablePicardSmoothSpace hf
  have hK := smoothFieldPicardRestriction f a ha hs
  obtain ⟨A, hOpen, hGroups, hAtl, hFib⟩ :=
    smoothGroupFibreIdentity V G ⟨U, a, ha, hs, hsm⟩ hK
  have hF : IsPicardFibreIdentity f A := hFib
  let Y : Langlands.AlgebraicGeometry.AlgebraicSpace S := ⟨picardFunctor f, hDiag, U, a, ha, hs⟩
  let H := OpenSubspaceGeometry.openSubspace Y A hOpen
  choose J hJ using hGroups
  have hComm (T : (Over S)ᵒᵖ) (x y : G.obj T) : x * y = y * x :=
    CategoryTheory.sheafify_mul_comm (fppfTopology S) (picardPresheafGrp f)
      (fun W (a b : (pullback f W.unop.hom).Pic) => mul_comm a b) x y
  obtain ⟨W, b, hbE, hbS, hbSmooth, hbAffine⟩ := hAtl
  refine ⟨H.toSheaf, subgroupPresheaf A J hJ hComm, subgroupPresheafIso A J hJ hComm,
    A.ι, hOpen, ?_, H.property, hSeparated V X f hf A hOpen hF,
    ⟨W, b, hbE, hbS, hbSmooth, inferInstance⟩, ?_⟩
  · intro T
    exact ⟨(J (op T)).subtype, fun _ => rfl⟩
  · intro K _ t Q ⟨rQ⟩
    obtain ⟨P, hP, ⟨rP⟩⟩ := hK K t
    let r := fieldIdentityRepresentation hF t rP
    let e := rQ.uniqueUpToIso r
    have : IsIso e.hom.left := (Over.forget (Spec (.of K))).map_isIso e.hom
    exact e.hom.left.homeomorph.connectedSpace_iff.mpr inferInstance

end Langlands.AbelianScheme
