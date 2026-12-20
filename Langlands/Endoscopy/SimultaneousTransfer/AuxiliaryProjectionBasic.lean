import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary
import Langlands.Endoscopy.SimultaneousTransfer.SchemeCentralizer
import Langlands.Endoscopy.SimultaneousTransfer.FixedTangent
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.BaseChangeReflection
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.AbelianScheme.KernelBaseChange
import Langlands.GroupScheme.Multiplicative

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme

universe u

/-- In characteristic zero the fixed subgroup of an endomorphism of an affine group
of finite type is represented by a smooth affine closed subgroup. -/
theorem exists_smooth_fixedModel {F : Type u} [Field F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (f : G ⟶ G) :
    ∃ (Z : GroupScheme (Spec (CommRingCat.of F))) (_ : Smooth Z.X.hom)
      (_ : IsAffineHom Z.X.hom) (i : Z ⟶ G),
      (endomorphismFixedSubgroup f).IsRepresentedBy i ∧ IsClosedSubgroup i := by
  obtain ⟨Z, i, hrep, hcl⟩ := endomorphismFixedSubgroup_isClosedRepresentable f
  have : IsClosedImmersion i.hom.hom.left := hcl
  have hw : Z.X.hom = i.hom.hom.left ≫ G.X.hom := (Over.w i.hom.hom).symm
  have haff : IsAffineHom Z.X.hom := by rw [hw]; infer_instance
  have hlft : LocallyOfFiniteType Z.X.hom := by rw [hw]; infer_instance
  exact ⟨Z, affineCartierSmooth F Z haff hlft, haff, i, hrep, hcl⟩

/-- Homomorphisms of group schemes are determined by their base change along a flat
surjective morphism. -/
theorem hom_eq_of_baseChange {S S' : Scheme.{u}} (b : S' ⟶ S) [Surjective b] [Flat b]
    {H G : GroupScheme S} {f g : H ⟶ G}
    (h : (GroupScheme.baseChange b).map f = (GroupScheme.baseChange b).map g) : f = g := by
  apply hom_ext_points
  intro T x
  let V : Over S' := (Over.pullback b).obj T
  let q : (Over.map b).obj V ⟶ T :=
    Over.homMk (pullback.fst T.hom b) pullback.condition
  have hq : Epi q.left := by
    change Epi (pullback.fst T.hom b)
    exact Flat.epi_of_flat_of_surjective _
  let x' : V ⟶ ((GroupScheme.baseChange b).obj H).X :=
    (baseChangePointsEquiv b H V).symm (q ≫ x)
  have hf : ∀ f : H ⟶ G, baseChangePointsEquiv b G V
      (x' ≫ ((GroupScheme.baseChange b).map f).hom.hom) = q ≫ x ≫ f.hom.hom := by
    intro f
    rw [baseChangePointsEquiv_comp, MulEquiv.apply_symm_apply, Category.assoc]
  have hp : q ≫ x ≫ f.hom.hom = q ≫ x ≫ g.hom.hom := by
    rw [← hf f, ← hf g, h]
  apply Over.OverMorphism.ext
  apply (cancel_epi q.left).mp
  exact congrArg (fun z => z.left) hp

/-- A central homomorphism is fixed by every inner automorphism. -/
theorem isCentral_comp_innerIso_hom {S : Scheme.{u}} {H G : GroupScheme S} {i : H ⟶ G}
    (hi : IsCentral i) (g : Over.mk (𝟙 S) ⟶ G.X) : i ≫ (G.innerIso g).hom = i := by
  apply hom_ext_points
  intro T x
  rw [Grp.comp_hom_hom, ← Category.assoc, GroupScheme.comp_innerIso_hom]
  rw [← (commute_of_mem_center (hi T x) (G.constantPoint g T)).eq, mul_inv_cancel_right]

variable {F : Type u} [Field F] {H J : GroupScheme (Spec (CommRingCat.of F))}

/-- A central homomorphism into a group is fixed by a geometrically inner automorphism. -/
theorem isCentral_comp_hom_of_geometricallyInner {C : GroupScheme (Spec (CommRingCat.of F))}
    {i : C ⟶ J} (hi : IsCentral i) {φ : J ≅ J} (hφ : GeometricallyInner φ) :
    i ≫ φ.hom = i := by
  obtain ⟨hs, hf, -⟩ := fieldExtension_fpqc F (AlgebraicClosure F)
  obtain ⟨t, ht⟩ := hφ
  apply hom_eq_of_baseChange (toAlgebraicClosure F)
  rw [Functor.map_comp, ← Functor.mapIso_hom, ht]
  exact isCentral_comp_innerIso_hom (IsCentral.baseChange (toAlgebraicClosure F) hi) t

namespace Auxiliary
variable {θ : H ≅ H} {φ : J ≅ J} (E : Auxiliary θ φ)

/-- The projection intertwines the twisted adjoint actions at a point and at its image. -/
theorem adjointAt_hom_comp_π (P : rationalPoints J) :
    (adjointAt φ P).hom ≫ E.π = E.π ≫ (adjointAt θ (E.project P)).hom := by
  rw [adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, Category.assoc, innerIso_hom_comp,
    ← Category.assoc, E.intertwines, Category.assoc]
  rfl

/-- The twisted adjoint action at any point is trivial on the central torus. -/
theorem i_comp_adjointAt_hom (P : rationalPoints J) : E.i ≫ (adjointAt φ P).hom = E.i := by
  rw [adjointAt, Iso.trans_hom, ← Category.assoc,
    isCentral_comp_hom_of_geometricallyInner E.central E.innerUp,
    isCentral_comp_innerIso_hom E.central]

end Auxiliary

end Langlands.Endoscopy.SimultaneousTransfer
