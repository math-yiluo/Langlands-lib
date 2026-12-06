# Twists of derived cone triangles by trivialized objects

Let `τ : F ⟶ G` be a natural transformation of additive functors between
Grothendieck abelian closed braided monoidal categories `C` and `D` whose
tensor products are additive in each variable, with derived categories and
functorial flat resolutions. Let `T = DerivedCone.derivedConeTriangle τ` be
its functor of derived cone triangles. As in module
`Langlands.CategoryTheory.DerivedConeTensorTriangle`, the data are:

* `e₁ : T ⋙ π₁ ≅ F'` and `e₂ : T ⋙ π₂ ≅ G'`, compatible with
  `α : F' ⟶ G'` (`hα`);
* distinguished triangles `F' X ⟶ G' X ⟶ Z X ⟶ F' X[1]` (`hd`);
* a tensor comparison `θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ` with
  components `T(X) ⊗ Λ(Y) ⟶ T(X ⊗ Y)`.

`tensorTwist e₁ e₂ hα hd θ X Y g : Z X₀ ⟶ Z X ⊗ Λ(Y)` is the twist at
`g : X₀ ⟶ X ⊗ Y`.

General lemmas:

* `whiskerRightUnitorTrans m`: for `m : L ⟶ 𝟙` in a monoidal category, the
  natural transformation `- ⊗ L ⟶ 𝟭` with components `(A ◁ m) ≫ ρ_A`.
* `comp_comp_eq_of_square`: a pasting of a square with a triangle.
* `transportMap_comp_eq_twist_comp_app`: let `H` be a functorial cone with
  distinguished triangles `hd`, `E` an endofunctor, `η : E ⟶ 𝟭` invertible at
  `V X`, and `m : X' ⟶ X` an isomorphism. Let `φ : E(H X) ⟶ H X'` satisfy
  `φ ≫ H(m) = η(H X)`. Then for `g : X₀ ⟶ X'`, the transported map of
  `g ≫ m` is the transported map of `g`, followed by the inverse
  (`invOrZero`) of the map transported from `φ` and by `η` at `V X`. The
  functorial cone API is in module `Langlands.CategoryTheory.FunctorialCone`.

Results on derived cone triangles:

* `tensorTriangleApp_hom₃_comp_rightUnitor`: let `t : Y ⟶ 𝟙` and
  `υ : Λ(𝟙) ⟶ 𝟙`, and suppose `θ` satisfies the unit law at `X`: its third
  component at `(X, 𝟙)` followed by `T(ρ_X)₃` is `(T(X)₃ ◁ υ) ≫ ρ`. Then
  the third component of `θ` at `(X, Y)` followed by `T((X ◁ t) ≫ ρ_X)₃` is
  `(T(X)₃ ◁ (Λ t ≫ υ)) ≫ ρ`.
* `transportMap_comp_rightUnitor`: under the same unit law, with `υ`
  invertible (the last hypothesis), `g : X₀ ⟶ X ⊗ Y` and an isomorphism
  `t : Y ≅ 𝟙`, the map transported by the functorial cone of `T` along
  `g ≫ (X ◁ t) ≫ ρ_X` is
  `tensorTwist … g ≫ (Z X ◁ (Λ t ≫ υ)) ≫ ρ_{Z X}`.

The unit law holds for the tensor comparisons of modules
`Langlands.CategoryTheory.DerivedConeTensorUnit` and
`Langlands.CategoryTheory.DerivedUnitConeTensorUnit`. The Library applies
`transportMap_comp_rightUnitor` to the vanishing cycles of strict charts
(module `Langlands.Correspondence.Laumon.VanishingBaseLineTrivialization`).

## Proof

`whiskerRightUnitorTrans` is natural by the exchange law and naturality of the
right unitor.

For `transportMap_comp_eq_twist_comp_app`, the map transported from `φ`
followed by the transported map of `m` is the map transported from
`φ ≫ H(m)` (`FunctorialCone.transportHom_comp_transportMap`). That is the
component of `η` at `V X` (`FunctorialCone.transportHom_eq_app`). The
transported map of the isomorphism `m` is an isomorphism
(`FunctorialCone.isIso_transportMap_of_isIso`), so the map transported from
`φ` is an isomorphism too, and `invOrZero` is its inverse. The claim follows
from `FunctorialCone.transportMap_comp`.

`tensorTriangleApp_hom₃_comp_rightUnitor` pastes two facts with
`comp_comp_eq_of_square`: the naturality of `θ` at `X` in the second variable
along `t`, and the unit law. The result is converted to the stated form with
the kernel-checked `kexact` (module `Langlands.Tactic.KernelCongr`).

`transportMap_comp_rightUnitor` is `transportMap_comp_eq_twist_comp_app` with
the following data:

* the functorial cone `FunctorialCone.ofTriangleFunctor` of `T`;
* the endofunctor `- ⊗ Λ(Y)`;
* `φ`, the third component of `tensorTriangleApp θ X Y`;
* `m = (X ◁ t) ≫ ρ_X`;
* `η = whiskerRightUnitorTrans (Λ t ≫ υ)`.

`η` is invertible because `Λ t ≫ υ` is. The hypothesis on `φ` is
`tensorTriangleApp_hom₃_comp_rightUnitor`, and `tensorTwist` is by definition
the transported map of `g` followed by the inverse of the map transported from
`φ`.
