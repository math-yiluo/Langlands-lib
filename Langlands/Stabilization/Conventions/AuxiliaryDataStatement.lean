import Langlands.Stabilization.Conventions.AuxiliaryData

/-! # Statement: Arthur's auxiliary data and test functions in the Library's framework

Arthur, *The endoscopic classification of representations*, §3.2, pp. 131–132, attaches to an
endoscopic datum an auxiliary datum: a central extension by an induced torus and an
`L`-embedding, and he assumes that it can be chosen so that the inner automorphism `θ̃'` of
the auxiliary group, relative to which Kottwitz–Shelstad's stable space is twisted, is trivial.
Mœglin–Waldspurger, vol. 1, I.2.1 and I.2.4, p. 34, allow an auxiliary space à torsion
intérieure. Both use test functions compactly supported modulo the central torus.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Conventions

open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open scoped PointInstances

universe u

/-- Arthur's auxiliary data in the Library's framework of
`Langlands.Endoscopy.SimultaneousTransfer.Auxiliary`:

* for every group scheme `J` over a field, the trivial twist `Iso.refl J` is geometrically inner,
  so Arthur's auxiliary group with trivial `θ̃'` satisfies the condition of the field
  `Auxiliary.innerUp`;
* over a nonarchimedean local field, for an auxiliary datum `E` whose projection on rational
  points is surjective and open with kernel the central torus (the first three fields of
  `Auxiliary.Action`), and for every character `χ` of `C(F)`, the test functions compactly
  supported modulo `C(F)` are exactly the Library's `Auxiliary.testSpace`, whose support condition
  is a compact bound on the projected support in `H(F)`. -/
def ArthurAuxiliaryStatement : Prop :=
  (∀ {F : Type u} [Field F] (J : GroupScheme (Spec (CommRingCat.of F))),
      GeometricallyInner (Iso.refl J)) ∧
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType J.X.hom] {θ : H ≅ H} {φ : J ≅ J} (E : Auxiliary θ φ),
    E.Action → ∀ χ : rationalPoints E.C.toGrp →* ℂˣ,
      moduloCenterTestSpace E χ = E.testSpace χ

end Langlands.Stabilization.Conventions
