import Langlands.Stabilization.Geometric.Descent.Components
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.Rational.SplitUnipotentTransport

/-! # Transport of rational points of component schemes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.Components.Model

open GroupScheme GroupScheme.IdentityComponent GroupScheme.GaloisPointComparison

variable {F : Type u} [Field F] {H K : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth H.X.hom] [IsAffineHom H.X.hom] [Smooth K.X.hom] [IsAffineHom K.X.hom]
    (m : Components.Model H) (n : Components.Model K) (e : H ≅ K)

private theorem quotient_comp_iso : RelativeRoot.IsFppfQuotient
    (SubgroupFunctor.range (identityComponentι H)) (e.hom ≫ n.proj) := by
  have h := n.quotient.comapIso e.symm
  rw [← SubgroupFunctor.range_comp_iso, ← mapIso_hom_identityComponentι,
    SubgroupFunctor.range_iso_comp] at h
  exact h

omit [Smooth H.X.hom] in
private theorem qc {V : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom V.X.hom]
    (p : H ⟶ V) : QuasiCompact p.hom.hom.left := by
  have : QuasiCompact (p.hom.hom.left ≫ V.X.hom) := by rw [Over.w]; infer_instance
  exact QuasiCompact.of_comp p.hom.hom.left V.X.hom

theorem existsUnique_iso : ∃! a : m.group ≅ n.group, m.proj ≫ a.hom = e.hom ≫ n.proj := by
  let := m.affine
  let := n.affine
  let := qc m.proj
  let := qc (e.hom ≫ n.proj)
  exact ⟨FppfQuotientComparison.iso m.quotient (quotient_comp_iso n e),
    FppfQuotientComparison.iso_fac _ _, FppfQuotientComparison.iso_unique _ _⟩

/-- The isomorphism induced on the two component schemes by `e`. -/
def transport : m.group ≅ n.group := (m.existsUnique_iso n e).exists.choose

theorem transport_fac : m.proj ≫ (m.transport n e).hom = e.hom ≫ n.proj :=
  (m.existsUnique_iso n e).exists.choose_spec

section Scalar

variable {L : Type u} [Field L] [Algebra F L] {A : GroupScheme (Spec (CommRingCat.of L))}
    [Smooth A.X.hom] [IsAffineHom A.X.hom] (a : Components.Model A) (l : baseChanged F L H ≅ A)

/-- Scalar extension on the component scheme, followed by transport to the
chosen model over the larger field. -/
def extendPoints : rationalPoints m.group →* rationalPoints a.group :=
  (rationalPoints.map ((m.extend L).transport a l).hom).comp (rationalExtend F L m.group)

theorem extendPoints_injective : Function.Injective (m.extendPoints a l) := by
  let := m.affine
  have : IsAffine m.group.X.left := isAffine_of_isAffineHom m.group.X.hom
  intro x y h
  let e' := (m.extend L).transport a l
  have h' : rationalExtend F L m.group x = rationalExtend F L m.group y := by
    have hh := congrArg (rationalPoints.map e'.inv) h
    change rationalPoints.map e'.inv (rationalPoints.map e'.hom (rationalExtend F L m.group x)) =
      rationalPoints.map e'.inv (rationalPoints.map e'.hom (rationalExtend F L m.group y)) at hh
    simpa only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, e'.hom_inv_id,
      Grp.id_hom_hom, Category.comp_id] using hh
  apply (rationalCoeffEquiv F m.group).injective
  apply GaloisPoint.extend_injective F L m.group
  simpa only [baseChangeCoeffEquiv_rationalExtend] using congrArg (baseChangeCoeffEquiv F L m.group) h'

theorem extendPoints_projection (b : rationalPoints H) :
    m.extendPoints a l (rationalPoints.map m.proj b) =
      rationalPoints.map a.proj (rationalPoints.map l.hom (rationalExtend F L H b)) := by
  refine (congrArg (rationalPoints.map ((m.extend L).transport a l).hom)
    (rationalExtend_map F L m.proj b)).trans ?_
  change rationalPoints.map ((m.extend L).transport a l).hom
    (rationalPoints.map (m.extend L).proj (rationalExtend F L H b)) = _
  rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
    transport_fac, Grp.comp_hom_hom, ← Category.assoc]
  rfl

end Scalar
end Langlands.Stabilization.Geometric.Descent.Components.Model
