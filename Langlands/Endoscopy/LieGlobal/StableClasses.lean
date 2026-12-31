import Langlands.Endoscopy.LieKernel.Comparison

/-! # Rational orbit representatives inside geometric Lie classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme Weighted Weighted.GeometricLie StableOrbit

universe u

section
variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

/-- Rational classes of the orbit over `K`, using fixed geometric points. -/
abbrev LieClasses (X : Additive (lieKernel G k)) :=
  RationalClasses (Points K G) (extend K G X)

/-- Rational Lie endpoint of the chosen transporter for a rational class. -/
def classVector [IsGalois k K] [LocallyOfFiniteType G.X.hom]
    (X : Additive (lieKernel G k)) (c : LieClasses K X) : Additive (lieKernel G k) :=
  endpoint K G X (classTransporter _ _ c)

/-- One base in the prescribed set per geometric orbit meeting it. -/
def StableBases (P : Set (Additive (lieKernel G k)))
    {I : Type u} (r : I → Additive (lieKernel G k)) : Prop :=
  (∀ i, r i ∈ P) ∧
  (∀ i j, r j ∈ LieKernel.stable G K (r i) → i = j) ∧
    ∀ Y ∈ P, ∃ i, Y ∈ LieKernel.stable G K (r i)

end

/-- Existence of bases and a rational transversal of the entire union
of their geometric classes, including the rational orbits missing `P`. -/
def StableClassesStatement : Prop :=
  ∀ {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] [IsGalois k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [Countable (Additive (lieKernel G k))]
    (P : Set (Additive (lieKernel G k))),
    (∃ (I : Type u) (_ : Countable I) (r : I → Additive (lieKernel G k)), StableBases K P r) ∧
    ∀ {I : Type u} (r : I → Additive (lieKernel G k)), StableBases K P r →
      let D := Σ i, LieClasses K (r i)
      let v := fun d : D => classVector K (r d.1) d.2
      (∀ d : D, v d ∈ LieKernel.stable G K (r d.1)) ∧
      (∀ d e : D, (∃ a : Points k G, adjoint G k a (v d) = v e) → d = e) ∧
      ∀ i Y, Y ∈ LieKernel.stable G K (r i) →
        ∃ c : LieClasses K (r i), ∃ a : Points k G, adjoint G k a (v ⟨i,c⟩) = Y

end Langlands.Endoscopy.LieGlobal
