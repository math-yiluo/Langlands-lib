import Langlands.GroupScheme.HenselianComponents
import Langlands.GroupScheme.IntegralModel.UnramifiedModelDescent

/-! # Integral cosets and geometric reduction components -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo
open LocalGalois.Separable
universe u v

/-- Evaluate an integral section using a presentation of the unramified
model, retaining the specified identification of its generic fibre. -/
def unramifiedValue {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (.of F))}
    (N : IntegralModel ↥𝒪[F] F G)
    {W : GroupScheme (Spec (.of ↥(fixedFieldIntegers F)))}
    (e : N.baseChangeUnramified.group ≅ W) :=
  N.baseChangeUnramified.integralPointMap.comp (rationalPoints.map e.inv)

/-- Equal components detect equality modulo the neutral integral subgroup.
A family meeting all components supplies representatives for every integral coset. -/
def UnramifiedComponentsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (.of F))}
    {M N : IntegralModel ↥𝒪[F] F G} [GeometricallyConnected M.group.X.hom]
    (φ : M.Hom N (𝟙 _)), IsRelativeIdentityComponent N.group φ.hom →
    ∀ {W : GroupScheme (Spec (.of ↥(fixedFieldIntegers F)))} [Smooth W.X.hom]
      [IsAffineHom W.X.hom] (e : N.baseChangeUnramified.group ≅ W),
    let r := reductionComponent (IsLocalRing.ResidueField (fixedFieldIntegers F)) W
    let f := unramifiedValue N e
    (∀ x y, r x = r y ↔ f x / f y ∈ M.baseChangeUnramified.integralPoints) ∧
    ∀ {I : Type v} (s : I → rationalPoints W), Function.Surjective (r ∘ s) →
      ∀ b ∈ N.baseChangeUnramified.integralPoints,
        ∃ i, b / f (s i) ∈ M.baseChangeUnramified.integralPoints

end Langlands.Ngo
