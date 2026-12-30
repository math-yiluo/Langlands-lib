import Langlands.Endoscopy.Nonstandard.PairedRootData
import Langlands.GroupScheme.Lie.FieldExtension
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.Ngo.ChevalleyRestriction
import Langlands.Ngo.ToralEquivarianceProof

/-! # The split characteristic of a transported Lie vector -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures.LaurentSplit

open Langlands.Ngo
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped _root_.CategoryTheory.MonObj

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance affineExtension {R L : Type} [Field R] [Field L] [Algebra R L]
    {M : GroupScheme (Spec (CommRingCat.of R))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap R L)).obj M).X.hom :=
  inferInstanceAs (IsAffineHom (pullback.snd M.X.hom (algebraBaseMap R L)))

section
variable {L : Type} [Field L] {U V W : GroupScheme (Spec (CommRingCat.of L))}

private theorem comp_target (f : U ⟶ V) (g : V ⟶ W) (z : lieKernel U L) :
    targetMap g L (targetMap f L z) = targetMap (f ≫ g) L z :=
  Subtype.ext (Category.assoc z.val f.hom.hom g.hom.hom)
end

variable {k F L : Type} [Field k] [Field F] [Field L] [Algebra k L] [Algebra F L]
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "b" => algebraBaseMap k L
local notation "u" => algebraBaseMap F L
local notation "HK" => Functor.obj (GroupScheme.baseChange b) H
local notation "GK" => Functor.obj (GroupScheme.baseChange u) G

variable (p : SplitPinning H) {D : BasedDatum.{0,0,0}} (e : RootPairing.Equiv p.rootDatum D.datum)
  (t : (CommGroupScheme.baseChange (algebraBaseMap k L)).obj p.torus ≅
    (CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)
  (z : lieKernel ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp L)
  (X : toralAlgebra k D.X →ₐ[k] L)

/-- Evaluate each character before and after the torus identification. -/
private theorem tangent (hw : ∀ wt : characterLattice p.torus,
    X (toralLinear k (e.weightEquiv wt)) =
      (characterValue (t.inv ≫ characterLattice.baseChange b p.torus wt) z.val : DualNumber L).snd) :
    IsToralTangent (kernelBaseChangeEquiv k L p.torus.toGrp L
      (targetMap (CommGroupScheme.groupHom t.inv) L z))
      (X.comp (toralAlgebraEquiv k e).toAlgHom) := by
  intro wt
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, toralAlgebraEquiv_linear, hw,
    characterValue_comp, characterValue_baseChange k L, kernelBaseChangeEquiv_val,
    lieKernelHom_val]

private theorem toral_value (χ : vectorScheme H ⟶ toralBase k p.rootDatum)
    (hχ : IsCharacteristicMap p χ) (ξ : lieKernel p.torus.toGrp L)
    (hξ : IsToralTangent ξ (X.comp (toralAlgebraEquiv k e).toAlgHom)) :
    vectorPoints H L (Additive.ofMul (targetMap p.inclusion L ξ)) ≫ χ ≫ (toralBaseIso k e).inv =
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom X).op ≫ toralCover k D.datum := by
  have hc : (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom X).op ≫ (toralSpaceIso k e).hom =
      (algSpec (CommRingCat.of k)).map
        (CommAlgCat.ofHom (X.comp (toralAlgebraEquiv k e).toAlgHom)).op :=
    ((algSpec (CommRingCat.of k)).map_comp (CommAlgCat.ofHom X).op
      (CommAlgCat.ofHom (toralAlgebraEquiv k e).toAlgHom).op).symm
  rw [← Category.assoc, hχ.toral_eq hξ, ← hc, Category.assoc _ (toralSpaceIso k e).hom,
    (toralEquivariance k _ _ _ _ _ _ _ _ e).1, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Transport the adjoint relation to the split group. The resulting vector has
characteristic equal to the image of the prescribed toral point. -/
theorem exists_vector (i : T.toGrp ⟶ G) (φ : HK ≅ GK)
    (hi : (GroupScheme.baseChange u).map i ≫ φ.inv =
      CommGroupScheme.groupHom t.inv ≫ (GroupScheme.baseChange b).map p.inclusion)
    (x : Additive (lieKernel G L)) (g : Lie.AffinePoints G L)
    (hg : adjoint G L g x = Additive.ofMul (targetMap i L (kernelBaseChangeEquiv F L T.toGrp L z)))
    (hw : ∀ wt : characterLattice p.torus, X (toralLinear k (e.weightEquiv wt)) =
      (characterValue (t.inv ≫ characterLattice.baseChange b p.torus wt) z.val : DualNumber L).snd)
    (χ : vectorScheme H ⟶ toralBase k p.rootDatum) (hχ : IsCharacteristicMap p χ) :
    ∃ y : Additive (lieKernel HK L),
      kernelBaseChangeLinearEquiv F L G L (targetMapLinear φ.hom L y) = x ∧
      vectorPoints H L (kernelBaseChangeLinearEquiv k L H L y) ≫ χ ≫ (toralBaseIso k e).inv =
        (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom X).op ≫ toralCover k D.datum := by
  let x' := (kernelBaseChangeLinearEquiv F L G L).symm x
  let y := targetMapLinear φ.inv L x'
  let g' := (affineBaseChangeEquiv F L G L).symm g
  let v := targetMap (CommGroupScheme.groupHom t.inv) L z
  refine ⟨y, ?_, ?_⟩
  · dsimp only [y, x']
    rw [targetMapLinear_inv_hom, LinearEquiv.apply_symm_apply]
  have hx : adjoint GK L g' x' = Additive.ofMul (targetMap ((GroupScheme.baseChange u).map i) L z) := by
    apply (kernelBaseChangeLinearEquiv F L G L).injective
    dsimp only [g', x']
    rw [kernelBaseChangeLinearEquiv_adjoint, MulEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hg]
    exact congrArg Additive.ofMul (kernelBaseChangeEquiv_target (K := L) i z).symm
  have hy : adjoint HK L (g' ≫ φ.inv.hom.hom) y =
      Additive.ofMul (targetMap ((GroupScheme.baseChange b).map p.inclusion) L v) := by
    dsimp only [y]
    rw [← lieKernelHomLinear_adjoint φ.inv g' x', hx]
    change Additive.ofMul (targetMap φ.inv L (targetMap ((GroupScheme.baseChange u).map i) L z)) = _
    rw [comp_target, hi, ← comp_target]
    rfl
  have hv : adjoint H L (affineBaseChangeEquiv k L H L (g' ≫ φ.inv.hom.hom))
      (kernelBaseChangeLinearEquiv k L H L y) =
      Additive.ofMul (targetMap p.inclusion L (kernelBaseChangeEquiv k L p.torus.toGrp L v)) := by
    rw [← kernelBaseChangeLinearEquiv_adjoint, hy]
    exact congrArg Additive.ofMul (kernelBaseChangeEquiv_target (K := L) p.inclusion v)
  rw [← Category.assoc, ← hχ.adjoint_eq (affineBaseChangeEquiv k L H L (g' ≫ φ.inv.hom.hom)),
    hv, Category.assoc]
  exact toral_value p e X χ hχ _ (tangent p e t z X hw)

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures.LaurentSplit
