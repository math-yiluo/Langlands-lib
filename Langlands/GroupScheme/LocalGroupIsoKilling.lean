import Langlands.GroupScheme.KillingPositiveIndexTransport
import Langlands.GroupScheme.LocalGroupIsoBaseChangeRecovery
import Langlands.GroupScheme.GaloisCocycle
import Langlands.GroupScheme.Lie.ScalarExtensionBracket
import Langlands.GroupScheme.Lie.FieldExtension
import Langlands.GroupScheme.Lie.FiniteDimensional

/-! # Pullbacks of ambient Killing forms under a local comparison -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace Langlands.GroupScheme.LocalGroupIso
open GaloisCocycle
open scoped Lie.FieldLie

/-- A pointwise comparison along a cover gives a commuting triangle of
actual homomorphisms after base change to the cover. -/
theorem toBaseChangeIso_comp_of_match {S : Scheme.{u}} {U : Over S}
    {Z G H : GroupScheme S} (φ : LocalGroupIso G H U) (i : Z ⟶ G) (j : Z ⟶ H)
    (h : ∀ {V : Over S} (a : V ⟶ U) (x : V ⟶ Z.X), φ.toFun a (x ≫ i.hom.hom) = x ≫ j.hom.hom) :
    (baseChange U.hom).map i ≫ φ.toBaseChangeIso.hom = (baseChange U.hom).map j := by
  apply hom_ext_points
  intro V x
  apply (baseChangePointsEquiv U.hom H V).injective
  rw [Grp.comp_hom_hom, ← Category.assoc, toBaseChangeIso_hom_points]
  change φ.toFun _ (baseChangePointsEquiv U.hom G V
    (x ≫ ((Over.pullback U.hom).mapGrp.map i).hom.hom)) =
    baseChangePointsEquiv U.hom H V (x ≫ ((Over.pullback U.hom).mapGrp.map j).hom.hom)
  rw [baseChangePointsEquiv_comp, baseChangePointsEquiv_comp, h]

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {G H Z : GroupScheme (Spec (CommRingCat.of K))}

local notation "B" => baseChange (algebraBaseMap K L)

/-- Extending two tangent vectors to a field extension extends the value of
their Killing pairing by the coefficient map. -/
theorem killing_kernelFieldExtension (G : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom ((B).obj G).X.hom]
    (x y : Additive (lieKernel G K)) :
    killingForm L (Additive (lieKernel ((B).obj G) L))
      (Additive.ofMul (Lie.kernelFieldExtension (K := L) G x.toMul))
      (Additive.ofMul (Lie.kernelFieldExtension (K := L) G y.toMul)) =
      algebraMap K L (killingForm K (Additive (lieKernel G K)) x y) := by
  let E := (Lie.kernelScalarExtensionLieEquiv G L).trans (Lie.kernelBaseChangeLieEquiv K L G).symm
  have he (v : Additive (lieKernel G K)) :
      E (1 ⊗ₜ[K] v) = Additive.ofMul (Lie.kernelFieldExtension (K := L) G v.toMul) := by
    change (Lie.kernelBaseChangeLieEquiv K L G).symm
      (Lie.kernelScalarExtensionLieEquiv G L (1 ⊗ₜ[K] v)) = _
    rw [Lie.kernelScalarExtensionLieEquiv_tmul, one_smul]
    rfl
  rw [← he, ← he, LieAlgebra.killingForm_of_equiv_apply]
  simp [killingForm, Algebra.algebraMap_eq_smul_one]

private theorem target_comp {F : Type u} [Field F] {P Q R : GroupScheme (Spec (CommRingCat.of F))}
    (f : P ⟶ Q) (g : Q ⟶ R) (v : lieKernel P F) :
    Lie.targetMap (f ≫ g) F v = Lie.targetMap g F (Lie.targetMap f F v) := by
  apply Subtype.ext
  exact (Category.assoc v.val f.hom.hom g.hom.hom).symm

/-- When a local isomorphism matches two homomorphisms from the same group,
their pullbacks of the ambient Killing pairings are equal over the base. -/
theorem killing_of_match [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] [IsAffineHom Z.X.hom]
    (φ : LocalGroupIso G H (cover K L)) (i : Z ⟶ G) (j : Z ⟶ H)
    (h : ∀ {V : Over (Spec (CommRingCat.of K))} (a : V ⟶ cover K L) (x : V ⟶ Z.X),
      φ.toFun a (x ≫ i.hom.hom) = x ≫ j.hom.hom) (x y : Additive (lieKernel Z K)) :
    killingForm K (Additive (lieKernel G K)) (Lie.targetMapLinear i K x) (Lie.targetMapLinear i K y) =
      killingForm K (Additive (lieKernel H K)) (Lie.targetMapLinear j K x) (Lie.targetMapLinear j K y) := by
  have : IsAffineHom ((B).obj G).X.hom := by
    change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap K L))
    infer_instance
  have : IsAffineHom ((B).obj H).X.hom := by
    change IsAffineHom (Limits.pullback.snd H.X.hom (algebraBaseMap K L))
    infer_instance
  let e : (B).obj G ≅ (B).obj H := φ.toBaseChangeIso
  have hi : (B).map i ≫ e.hom = (B).map j := φ.toBaseChangeIso_comp_of_match i j h
  let E := lieKernelLieEquivOfIso e L
  have he (v : Additive (lieKernel Z K)) :
      E (Additive.ofMul (Lie.kernelFieldExtension (K := L) G (Lie.targetMapLinear i K v).toMul)) =
        Additive.ofMul (Lie.kernelFieldExtension (K := L) H (Lie.targetMapLinear j K v).toMul) := by
    change Additive.ofMul (Lie.targetMap e.hom L
      (Lie.kernelFieldExtension (K := L) G (Lie.targetMap i K v.toMul))) =
      Additive.ofMul (Lie.kernelFieldExtension (K := L) H (Lie.targetMap j K v.toMul))
    rw [Lie.kernelFieldExtension_target, Lie.kernelFieldExtension_target, ← target_comp, hi]
  apply (algebraMap K L).injective
  rw [← killing_kernelFieldExtension, ← killing_kernelFieldExtension, ← he, ← he,
    LieAlgebra.killingForm_of_equiv_apply]

end Langlands.GroupScheme.LocalGroupIso
