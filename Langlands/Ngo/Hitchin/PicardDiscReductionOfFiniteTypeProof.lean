import Langlands.Ngo.Hitchin.PicardDiscAffineProof
import Langlands.Ngo.Hitchin.PicardKernelThinProof
import Langlands.Ngo.Hitchin.PicardKernelAffineExtensionProof
import Langlands.GroupScheme.ProductProperties

/-! # The product description of the stack kernel from its affine form -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Hitchin

/-- The product description with its identification with the local reductions
follows from the description on affine tests, thinness of the stack kernel, and
extension of a representation from affine tests. -/
theorem picardDiscReductionOfFiniteType_of (ha : PicardDiscAffineReductionStatement.{u})
    (hthin : PicardKernelThinStatement.{u}) (hext : PicardKernelAffineExtensionStatement.{u}) :
    PicardDiscReductionOfFiniteTypeStatement.{u} := by
  intro k _ X _ _ Ω _ _ t J H j hJa hHa hJs hHs V hV S hS Q d hQa hQf hd hJda hHda hJds hHds P
  obtain ⟨β, hnat, hmul, hred⟩ :=
    ha k X Ω t j hJa hHa hJs hHs V hV S hS Q d hd hJda hHda hJds hHds P
  have hth : ∀ (T : Over (Spec (.of Ω)))
      (R R' : picardKernelFiber (Over.mk (projection X (Over.mk t))) j T),
      Subsingleton (R ⟶ R') := fun T R R' => hthin k X Ω t j hJa hJs V hV S hS T R R'
  have hpa : IsAffineHom (GroupScheme.pi Q).X.hom := prop_pi_hom @IsAffineHom Q hQa
  have hpf : LocallyOfFiniteType (GroupScheme.pi Q).X.hom :=
    prop_pi_hom @LocallyOfFiniteType Q hQf
  have h2 := hext Ω (Over.mk (X := Spec (.of Ω)) (projection X (Over.mk t))) j hJa
    _ (by exact hpa) (by exact hpf) β hnat hth (by
      set_option backward.isDefEq.respectTransparency true in
      set_option backward.isDefEq.respectTransparency.types true in
      with_reducible exact hmul)
  obtain ⟨E, e, he⟩ := h2
  refine ⟨E, e, fun A (F : picardKernelFiber (Over.mk (X := Spec (.of Ω))
    (projection X (Over.mk t))) j ((algSpec (CommRingCat.of Ω)).obj (op A))) x => ?_⟩
  rw [← Category.assoc]
  change IsDiscReduction j F (d x) ((P x).incl A
    ((E.point F ≫ e.hom.hom.hom) ≫ (Pi.π Q x).hom.hom))
  rw [he A F]
  set_option backward.isDefEq.respectTransparency true in
  set_option backward.isDefEq.respectTransparency.types true in
  with_reducible exact hred A F x

/-- Extend the affine description to a representation with the specified disc reductions. -/
theorem picardDiscReductionOfFiniteType : PicardDiscReductionOfFiniteTypeStatement.{u} :=
  picardDiscReductionOfFiniteType_of picardDiscAffineReductionStatement picardKernelThin
    picardKernelAffineExtension

end Langlands.Ngo.Hitchin
