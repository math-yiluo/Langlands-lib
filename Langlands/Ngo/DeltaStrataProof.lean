import Langlands.Ngo.DeltaStrata

/-!
# Geometric lifts compute the defect of a scheme point

A geometric point `a : Spec K ⟶ A` factors through the spectrum of the residue field
at its image `x`; the resulting embedding of `κ(x)` into the algebraically closed
field `K` extends to the chosen algebraic closure of `κ(x)`. Hence `a` is obtained
from the canonical geometric point over `x` by precomposition with a morphism of
spectra of algebraically closed fields, and an extension-invariant defect takes the
same value on both.
-/

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.SchemeFiberGeometry (componentCountGeometricPoint)

universe u

namespace Langlands.Ngo

/-- The canonical geometric point over `x` lies over `x`. -/
theorem componentCountGeometricPoint_closedPoint {A : Scheme.{u}} (x : A) :
    componentCountGeometricPoint x
      (IsLocalRing.closedPoint (AlgebraicClosure (A.residueField x))) = x := by
  rw [componentCountGeometricPoint]
  exact Scheme.fromSpecResidueField_apply x _

/-- Every geometric point over `x` is obtained from the canonical geometric point over
`x` by precomposition with a morphism of spectra of algebraically closed fields. -/
theorem exists_comp_componentCountGeometricPoint {A : Scheme.{u}} (K : Type u) [Field K]
    [IsAlgClosed K] (a : Spec (CommRingCat.of K) ⟶ A) :
    ∃ e : Spec (CommRingCat.of K) ⟶
        Spec (CommRingCat.of (AlgebraicClosure (A.residueField (a (IsLocalRing.closedPoint K))))),
      e ≫ componentCountGeometricPoint (a (IsLocalRing.closedPoint K)) = a := by
  set x := a (IsLocalRing.closedPoint K)
  let φ : A.residueField x ⟶ CommRingCat.of K := A.descResidueField (Scheme.stalkClosedPointTo a)
  have hφ : Spec.map φ ≫ A.fromSpecResidueField x = a :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K A a
  let : Algebra (A.residueField x) K := φ.hom.toAlgebra
  let ψ : AlgebraicClosure (A.residueField x) →ₐ[A.residueField x] K := IsAlgClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom), ?_⟩
  have hψ : CommRingCat.ofHom (algebraMap (A.residueField x)
      (AlgebraicClosure (A.residueField x))) ≫ CommRingCat.ofHom ψ.toRingHom = φ := by
    ext r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
    rfl
  rw [componentCountGeometricPoint, ← Category.assoc, ← Spec.map_comp, hψ, hφ]

/-- Under extension invariance, every geometric lift of a scheme point computes the
defect at that point. -/
theorem deltaAtPoint_closedPoint {A : Scheme.{u}} (D : GeometricDeltaFunction A)
    (hD : DeltaExtensionInvariant A D) (K : Type u) [Field K] [IsAlgClosed K]
    (a : Spec (CommRingCat.of K) ⟶ A) :
    deltaAtPoint A D (a (IsLocalRing.closedPoint K)) = D K a := by
  obtain ⟨e, he⟩ := exists_comp_componentCountGeometricPoint K a
  rw [deltaAtPoint, ← hD _ K _ e, he]

/-- Geometric lifts detect the defect of any scheme point and of its pullbacks. -/
theorem deltaGeometricPoint : DeltaGeometricPointStatement.{u} := by
  intro A D hD
  refine ⟨fun x d ↦ ⟨fun hx ↦ ?_, ?_⟩, fun K _ _ a ↦ deltaAtPoint_closedPoint D hD K a,
    fun P p K _ _ b d ↦ ?_⟩
  · exact ⟨AlgebraicClosure (A.residueField x), inferInstance, inferInstance,
      componentCountGeometricPoint x, componentCountGeometricPoint_closedPoint x, hx⟩
  · rintro ⟨K, _, _, a, rfl, had⟩
    exact (deltaAtPoint_closedPoint D hD K a).trans had
  · change deltaAtPoint A D ((b ≫ p) (IsLocalRing.closedPoint K)) = d ↔ D K (b ≫ p) = d
    rw [deltaAtPoint_closedPoint D hD K]

end Langlands.Ngo
