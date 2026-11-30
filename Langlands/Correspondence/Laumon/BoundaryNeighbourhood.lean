import Langlands.Correspondence.Laumon.BoundaryMonodromy
import Langlands.Correspondence.Laumon.InertiaNeighbourhoodMaps
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.ExtendOverInertia
import WeilConjectures.SixFunctors.ProEtale.GenericPoint

noncomputable section

universe u

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry
open scoped Pointwise

namespace Langlands.Henniart.Laumon

open Scheme ProEtale

instance weaklyEtale_curveGenericPoint (C : Scheme.{u}) [IsIntegral C]
    (U : C.Opens) [Nonempty U] : WeaklyEtale (curveGenericPoint C U) := by
  have h : WeaklyEtale (curveGenericPoint C U ≫ U.ι) := by
    rw [curveGenericPoint, Scheme.Opens.fromSpecStalkOfMem_ι]
    infer_instance
  exact WeaklyEtale.of_comp _ U.ι

section Neighbourhood

attribute [local instance] Ideal.Quotient.field

/-- The inertia invariants in the localized integral closure, as a bundled ring. -/
abbrev inertiaIntegersObj {R K Ω : Type u} [CommRing R] [Field K] [Field Ω]
    [Algebra R K] [Algebra K Ω] [Algebra R Ω] [IsScalarTower R K Ω]
    (Q : Ideal (integralClosure R Ω)) [Q.IsPrime] : CommRingCat.{u} :=
  .of (Ideal.inertiaInvariants K Q)

variable {C : Scheme.{u}} [IsIntegral C] {W : C.Opens} [Nonempty W]
  (hW : IsAffineOpen W)
  (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) [Q.IsMaximal]

set_option quotPrecheck false in
local notation "A" Q =>
  Ideal.inertiaInvariants (R := Γ(C, W)) C.functionField (Ω := SeparableClosure C.functionField) Q

set_option quotPrecheck false in
local notation "Aₛ" Q =>
  inertiaIntegersObj (R := Γ(C, W)) (K := C.functionField) (Ω := SeparableClosure C.functionField) Q

/-- The lift of the closed geometric point to the spectrum of the inertia invariants. -/
abbrev boundaryClosedLift :
    Spec (.of (AlgebraicClosure (integralClosure Γ(C, W) (SeparableClosure C.functionField) ⧸ Q))) ⟶
    Spec (Aₛ Q) :=
  Spec.map (R := Aₛ Q)
    (ConcreteCategory.ofHom (C := CommRingCat) (inertiaClosedLift (K := C.functionField) Q).toRingHom)

/-- The closed lift is a lift over the curve. -/
theorem boundaryClosedLift_comp :
    boundaryClosedLift Q ≫ specInertiaInvariantsTo hW Q = placeGeometricPoint C W hW Q := by
  rw [← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  ext r
  exact (inertiaClosedLift (K := C.functionField) Q).commutes r

/-- The closed lift lands at the closed point of the local spectrum. -/
theorem boundaryClosedLift_closedPoint [IsLocalRing (A Q)] :
    boundaryClosedLift Q (IsLocalRing.closedPoint _) =
      IsLocalRing.closedPoint (A Q) :=
  IsLocalRing.comap_closedPoint (inertiaClosedLift (K := C.functionField) Q).toRingHom

/-- The lift of the separable-closure point to the spectrum of the inertia invariants. -/
abbrev boundaryGenericLift :
    Spec (.of (SeparableClosure C.functionField)) ⟶
      Spec (Aₛ Q) :=
  Spec.map (R := Aₛ Q)
    (ConcreteCategory.ofHom (C := CommRingCat)
      (Ideal.inertiaInvariantsToField C.functionField Q).toRingHom)

/-- The generic lift is a lift over the curve. -/
theorem boundaryGenericLift_comp (U : C.Opens) [Nonempty U] :
    boundaryGenericLift Q ≫ specInertiaInvariantsTo hW Q =
      (specFieldMap C.functionField (SeparableClosure C.functionField) ≫ curveGenericPoint C U) ≫ U.ι := by
  rw [Category.assoc, curveGenericPoint, Scheme.Opens.fromSpecStalkOfMem_ι]
  change _ = _ ≫ C.fromSpecFunctionField
  rw [hW.fromSpecFunctionField_eq, ← Category.assoc, ← Spec.map_comp]
  rw [← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun r ↦
    ((Ideal.inertiaInvariantsToField C.functionField Q).commutes r).trans
      (IsScalarTower.algebraMap_apply Γ(C, W) C.functionField (SeparableClosure C.functionField) r))

/-- The comparison morphism of neighbourhoods at conjugate places. -/
abbrev boundaryNeighbourhoodMap
    (Q' : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) [Q'.IsMaximal]
    (τ : Gal(SeparableClosure C.functionField/C.functionField)) (hτ : Q' = τ • Q) :
    Spec (Aₛ Q') ⟶ Spec (Aₛ Q) :=
  Spec.map (R := Aₛ Q) (S := Aₛ Q')
    (ConcreteCategory.ofHom (C := CommRingCat) (conjugateInertiaNeighbourhood Q Q' τ hτ).toRingHom)

/-- Transport between conjugate neighbourhoods is over the curve. -/
theorem boundaryNeighbourhoodMap_comp
    (Q' : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) [Q'.IsMaximal]
    (τ : Gal(SeparableClosure C.functionField/C.functionField)) (hτ : Q' = τ • Q) :
    boundaryNeighbourhoodMap Q Q' τ hτ ≫ specInertiaInvariantsTo hW Q =
      specInertiaInvariantsTo hW Q' := by
  rw [← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext
    (conjugateInertiaNeighbourhood Q Q' τ hτ).commutes)

/-- The generic lifts commute with the morphism of neighbourhoods induced by Galois transport. -/
theorem boundaryGenericLift_conjugate
    (Q' : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) [Q'.IsMaximal]
    (τ : Gal(SeparableClosure C.functionField/C.functionField)) (hτ : Q' = τ • Q) :
    boundaryGenericLift Q' ≫ boundaryNeighbourhoodMap Q Q' τ hτ =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ boundaryGenericLift Q := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext (inertiaInvariantsToField_conjugate Q Q' τ hτ))

/-- The closed lifts commute with a lift of the Galois transport on residue fields. -/
theorem boundaryClosedLift_conjugate
    (Q' : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) [Q'.IsMaximal]
    (τ : Gal(SeparableClosure C.functionField/C.functionField)) (hτ : Q' = τ • Q)
    (τ' : AlgebraicClosure (integralClosure Γ(C, W) (SeparableClosure C.functionField) ⧸ Q)
      ≃ₐ[Γ(C, W)] AlgebraicClosure (integralClosure Γ(C, W) (SeparableClosure C.functionField) ⧸ Q'))
    (hτ' : ∀ b : integralClosure Γ(C, W) (SeparableClosure C.functionField),
      τ' (algebraMap _ _ (Ideal.Quotient.mk Q b)) =
        algebraMap _ _ (Ideal.Quotient.mk Q' (τ • b))) :
    boundaryClosedLift Q' ≫ boundaryNeighbourhoodMap Q Q' τ hτ =
      (Scheme.Spec.mapIso τ'.symm.toRingEquiv.toCommRingCatIso.op).inv ≫ boundaryClosedLift Q := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext (inertiaClosedLift_conjugate Q Q' τ hτ τ' hτ'))

end Neighbourhood

section WeaklyEtale

variable {k : Type u} [Field k] [Finite k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsIntegral C] {W : C.Opens} (hW : IsAffineOpen W) [Nonempty W] [IsDedekindDomain Γ(C, W)]
  (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) [Q.IsMaximal]
  (z : C.finitePoints) (hzW : z.1 ∈ W) [Q.LiesOver (hW.primeIdealOf ⟨z.1, hzW⟩).asIdeal]

include z hzW in
/-- The inertia-invariant neighbourhood of a place on a Dedekind chart is weakly étale. -/
theorem weaklyEtale_specInertiaInvariantsTo : WeaklyEtale (specInertiaInvariantsTo hW Q) := by
  have := indEtale_inertiaInvariants_of_isAffineOpen hW Q z hzW
  infer_instance

end WeaklyEtale

end Langlands.Henniart.Laumon
