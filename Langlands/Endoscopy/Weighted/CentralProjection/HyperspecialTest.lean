import Langlands.Endoscopy.Weighted.CentralProjection.IsogenyDenominator
import Langlands.Endoscopy.Weighted.CentralProjection.ToralValuation
import Langlands.GroupScheme.Lie.VectorSchemeProof
import Langlands.GroupScheme.Lie.Functoriality
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # The integral Lie test under a central isogeny -/

noncomputable section

open CategoryTheory AlgebraicGeometry ValuativeRel
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Endoscopy.Weighted.CentralProjection

open GroupScheme Nonstandard Module

universe u i v

variable {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom]
  (F : Type u) [Field F] [Algebra R F] (S : Type u) [CommRing S] [Algebra R S]

/-- Tangent vectors to the identity in the integral model, mapped to the generic field. -/
def modelLattice : AddSubgroup (Additive (lieKernel G F)) :=
  (lieKernelMapLinear G (Algebra.ofId R F)).toAddMonoidHom.range

/-- Integral character differentials and root coordinates after a splitting extension.
Only generation of the cotangent module is needed. -/
structure CotangentGenerators (X : Type v) [AddCommGroup X] (I : Type i) where
  torus : X →+ S ⊗[R] Lie.identityCotangent G
  root : I → S ⊗[R] Lie.identityCotangent G
  span : Submodule.span S (Set.range torus ∪ Set.range root) = ⊤

variable {F S G} {E : Type u} [Field E] [Algebra R E] [Algebra S E] [IsScalarTower R S E]
  {X : Type v} [AddCommGroup X] {I : Type i}

/-- Extend a rational tangent functional to the splitting ring. -/
def cotangentEval (S : Type u) [CommRing S] [Algebra R S] [Algebra S E] [IsScalarTower R S E]
    (f : F →ₐ[R] E) (x : Additive (lieKernel G F)) : S ⊗[R] Lie.identityCotangent G →ₗ[S] E :=
  (f.toLinearMap.comp (Lie.kernelFunctional G F x)).liftBaseChange S

/-- Evaluation of the toral component on characters. -/
def CotangentGenerators.toral (c : CotangentGenerators G S X I) (f : F →ₐ[R] E)
    (x : Additive (lieKernel G F)) : X →+ E :=
  (cotangentEval S f x).toAddMonoidHom.comp c.torus

/-- Coordinates in the root directions. -/
def CotangentGenerators.rootCoord (c : CotangentGenerators G S X I) (f : F →ₐ[R] E)
    (x : Additive (lieKernel G F)) (a : I) : E := cotangentEval S f x (c.root a)

/-- The root isomorphisms and the cocharacter map of the cover in integral coordinates. -/
def CoverCoordinates {C : GroupScheme (Spec R)} [IsAffineHom C.X.hom] (D : BasedDatum.{i,v,v})
    (f : F →ₐ[R] E) (c : CotangentGenerators G S D.X D.I)
    (b : CotangentGenerators C S (Dual ℤ (corootLattice D)) D.I) (j : C ⟶ G) : Prop :=
  ∀ y : Additive (lieKernel C F),
    (∀ χ, c.toral f (Lie.targetMapLinear j F y) χ = b.toral f y (centralPull D χ).2) ∧
    c.rootCoord f (Lie.targetMapLinear j F y) = b.rootCoord f y

/-- Coordinates of a vector from the connected center. -/
def CenterCoordinates (D : BasedDatum.{i,v,v}) (f : F →ₐ[R] E)
    (c : CotangentGenerators G S D.X D.I) (z : Additive (lieKernel G F))
    (a : Dual ℤ (centralLattice D) →+ E) : Prop :=
  (∀ χ, c.toral f z χ = a (centralPull D χ).1) ∧ c.rootCoord f z = 0

/-- Test vectors on the actual model by integral generators, then compare the ambient
and covering lattices and their units with the positive central term retained. -/
def HyperspecialTestStatement : Prop :=
  ∀ {R : CommRingCat.{u}} {F S E : Type u} [Field F] [CommRing S] [Field E]
    [Algebra R F] [Algebra R S] [Algebra R E] [Algebra S E] [IsScalarTower R S E]
    [ValuativeRel E] (f : F →ₐ[R] E),
    Valuation.Integers ((valuation E).comap f.toRingHom) R → Valuation.Integers (valuation E) S →
    ∀ (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom],
    (∀ {X : Type v} [AddCommGroup X] {I : Type i} (c : CotangentGenerators G S X I)
      (x : Additive (lieKernel G F)), x ∈ modelLattice G F ↔
      (∀ χ, valuation E (c.toral f x χ) ≤ 1) ∧ (∀ a, valuation E (c.rootCoord f x a) ≤ 1)) ∧
    ∀ (C : GroupScheme (Spec R)) [IsAffineHom C.X.hom] (j : C ⟶ G) (p : ℕ)
      [CharP (IsLocalRing.ResidueField (valuation E).integer) p], p.Prime →
      ∀ (D : BasedDatum.{i,v,v}), finrank ℤ D.Y + 1 < p →
      ∀ (c : CotangentGenerators G S D.X D.I)
        (b : CotangentGenerators C S (Dual ℤ (corootLattice D)) D.I), CoverCoordinates D f c b j →
        modelLattice C F = (modelLattice G F).comap (Lie.targetMapLinear j F).toAddMonoidHom ∧
        ∀ (z : Additive (lieKernel G F)) (a : Dual ℤ (centralLattice D) →+ E),
          CenterCoordinates D f c z a → Positive a →
          z ∈ modelLattice G F ∧ ∀ y : Additive (lieKernel C F),
            z + Lie.targetMapLinear j F y ∈ modelLattice G F ↔ y ∈ modelLattice C F

end Langlands.Endoscopy.Weighted.CentralProjection
