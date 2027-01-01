import Langlands.GroupScheme.WeilNormOneComparisonStatement
import Langlands.GroupScheme.KottwitzKillingDivisionStatement
import Langlands.GroupScheme.Lie.ScalarExtensionBracket

/-! # Ambient Killing restrictions for a Weil-restricted division factor -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme
open CentralSimple CentralSimpleUnits GaloisCocycle KottwitzHilbert
open scoped Lie.FieldLie

/-- The norm-one groups of a division algebra and its split model admit a
geometric inner comparison which controls all matching ambient Killing forms. -/
def KottwitzKillingWeilStatement : Prop :=
  ∀ {k E Ω D : Type u} [Field k] [CharZero k] [Field E] [CharZero E]
    [Algebra k E] [FiniteDimensional k E] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    [DivisionRing D] [Algebra E D] [FiniteDimensional E D] [Algebra.IsCentral E D]
    [Algebra k D] [IsScalarTower k E D] {n : ℕ} [NeZero n], reducedDegree E D = n →
    let P := AffineWeil.groupScheme k E (normOne E D)
    let Q := AffineWeil.groupScheme k E (normOne E (Matrix (Fin n) (Fin n) E))
    letI : IsAffineHom P.X.hom := isAffineHom_of_isAffine _
    letI : IsAffineHom Q.X.hom := isAffineHom_of_isAffine _
    ∃ φ : LocalGroupIso P Q (cover k Ω),
      (∀ σ : Ω ≃ₐ[k] Ω, ∃ c : cover k Ω ⟶ P.X,
        ∀ {U : Over (Spec (CommRingCat.of k))} (a : U ⟶ cover k Ω) (x : U ⟶ P.X),
          φ.toFun a ((a ≫ c) * x * (a ≫ c)⁻¹) = φ.toFun (a ≫ arrow k Ω σ) x) ∧
      ∀ {G H : GroupScheme (Spec (CommRingCat.of k))}
        [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
        [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
        (i : Q ⟶ G) (j : P ⟶ H) (ψ : LocalGroupIso H G (cover k Ω)),
        Function.Injective (Lie.targetMapLinear i k) →
        (∀ {U : Over (Spec (CommRingCat.of k))} (a : U ⟶ cover k Ω) (x : U ⟶ P.X),
          φ.toFun a x ≫ i.hom.hom = ψ.toFun a (x ≫ j.hom.hom)) →
        TraceDecomposition (n - 1)
          (fun x => killingForm k (Additive (lieKernel G k))
            (Lie.targetMapLinear i k x) (Lie.targetMapLinear i k x))
          (fun y => killingForm k (Additive (lieKernel H k))
            (Lie.targetMapLinear j k y) (Lie.targetMapLinear j k y))

end Langlands.GroupScheme
