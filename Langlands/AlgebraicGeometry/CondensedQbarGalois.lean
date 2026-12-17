import Langlands.AlgebraicGeometry.CondensedQbarPairing
import WeilConjectures.Mathlib.RingTheory.Henselian
import Mathlib.RepresentationTheory.Basic

/-! # Residue field Galois actions and specialization over a strictly henselian base -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open Langlands.Geometry.Perverse

namespace Langlands.AlgebraicGeometry

/-- Automorphisms of the algebraic closure used for the chosen geometric point. -/
abbrev ResidueGalois (X : Scheme.{u}) (x : X) :=
  AlgebraicClosure (X.residueField x) ≃ₐ[X.residueField x] AlgebraicClosure (X.residueField x)

/-- Precompose lifts of the geometric point with the spectrum of a field automorphism. -/
def residueGaloisPointMap (X : Scheme.{u}) (x : X) (g : ResidueGalois X x) :
    residueProEtalePoint X x ⟶ residueProEtalePoint X x := by
  let a : Over.mk (geometricPoint X x) ⟶ Over.mk (geometricPoint X x) :=
    Over.homMk (Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom)) (by
      have hg : CommRingCat.ofHom (algebraMap (X.residueField x)
          (AlgebraicClosure (X.residueField x))) ≫ CommRingCat.ofHom g.toRingEquiv.toRingHom =
          CommRingCat.ofHom (algebraMap (X.residueField x) (AlgebraicClosure (X.residueField x))) := by
        ext r
        exact g.commutes r
      change Spec.map _ ≫ geometricPoint X x = geometricPoint X x
      unfold geometricPoint
      rw [← Spec.map_comp_assoc, hg])
  refine ⟨⟨fun _ => ↾fun z => ULift.up (a ≫ z.down), ?_⟩⟩
  intro U V f
  apply ConcreteCategory.hom_ext
  rintro ⟨z⟩
  exact congrArg ULift.up (Category.assoc a z ((Scheme.ProEt.forget X).map f)).symm

/-- The action on a module fibre is induced by transport of geometric germs. -/
def IsCondensedQbarGaloisAction (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) (x : X)
    (M : Modules ℓ X)
    (ρ : Representation (PadicAlgCl ℓ) (ResidueGalois X x) ((fiber ℓ X x).obj M)) : Prop :=
  ∀ g, ∃ α : fiber ℓ X x ⟶ fiber ℓ X x,
    TransportsGeometricGerms ℓ X x x (residueGaloisPointMap X x g) α ∧ ρ g = (α.app M).hom

/-- Specialization by evaluating sections extending lifts of the closed point. -/
def IsSectionSpecialization (X : Scheme.{u}) (s t : X)
    (f : residueProEtalePoint X s ⟶ residueProEtalePoint X t) : Prop :=
  ∀ (U : X.ProEt) (a : (residueProEtalePoint X t).fiber.obj U),
    ∃ l : X ⟶ U.left, l ≫ U.hom = 𝟙 X ∧ geometricPoint X t ≫ l = a.down.left ∧
      geometricPoint X s ≫ l = (f.hom.app U a).down.left

/-- Residue Galois representations are natural and preserve coefficient pairings.
On a strictly henselian local base, specialization by sections gives fixed vectors. -/
def CondensedQbarGaloisStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime],
    (∀ (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X] (x : X),
      (∀ M : Modules ℓ X, ∃! ρ, IsCondensedQbarGaloisAction ℓ X x M ρ) ∧
      (∀ (M N : Modules ℓ X) (a : M ⟶ N) ρ τ,
        IsCondensedQbarGaloisAction ℓ X x M ρ → IsCondensedQbarGaloisAction ℓ X x N τ →
          ∀ g v, (fiber ℓ X x).map a (ρ g v) = τ g ((fiber ℓ X x).map a v)) ∧
      (∀ (M : Modules ℓ X) (b : CondensedQbarPairing ℓ X M), IsAlternatingCoefficientPairing ℓ X M b →
        ∀ B ρ, IsGeometricFiberPairing ℓ X M b x B → IsCondensedQbarGaloisAction ℓ X x M ρ →
          ∀ g v w, B (ρ g v) (ρ g w) = B v w)) ∧
    (∀ (R : Type u) [CommRing R] [IsStrictlyHenselianLocalRing R]
      [TopologicalSpace.NoetherianSpace (Spec (.of R))] (s : Spec (.of R)),
      let X := Spec (.of R)
      let t := closedPoint R
      ∃ (f : residueProEtalePoint X s ⟶ residueProEtalePoint X t)
        (α : fiber ℓ X t ⟶ fiber ℓ X s), IsSectionSpecialization X s t f ∧
          TransportsGeometricGerms ℓ X s t f α ∧
          ∀ (M : Modules ℓ X) ρ, IsCondensedQbarGaloisAction ℓ X s M ρ →
            ∀ g v, ρ g (α.app M v) = α.app M v)

end Langlands.AlgebraicGeometry
