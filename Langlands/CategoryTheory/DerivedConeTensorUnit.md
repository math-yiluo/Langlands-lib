# The tensor comparison of derived cone triangles at the unit

Let `τ : F ⟶ G` be a natural transformation of additive functors between
Grothendieck abelian closed braided monoidal categories `C` and `D` whose
tensor products are additive in each variable, with derived categories and
functorial flat resolutions on both. Let `T = DerivedCone.derivedConeTriangle τ`
be its functor of derived cone triangles. Let
`derivedConeTensorHom t Λ e : T(X) ⊗ Λ(Y) ⟶ T(X ⊗ Y)` be the tensor
comparison of module `Langlands.CategoryTheory.DerivedConeTensor`. It is built
from chain-level data `t : ChainTensorData τ` (tensorators `t.a`, `t.b` of
`F` and `G` on complexes) and an identification
`e : ιKFlat ⋙ Q ⋙ Λ ≅ ιKFlat ⋙ F ⋙ Q` of `Λ` with `F` on K-flat complexes,
whose component at a K-flat complex `P` is written `eApp Λ e P`.

Hypotheses of the main results:

* `u : F(𝟙) ⟶ 𝟙`, a map of complexes, with the unit laws
  `ha : t.a K 𝟙 ≫ F(ρ_K) = (F K ◁ u) ≫ ρ` and
  `hb : t.b K 𝟙 ≫ G(ρ_K) = (G K ◁ u) ≫ ρ` for all complexes `K`;
* `hP`: the unit complex of `C` is K-flat;
* `υ : Λ(𝟙) ⟶ 𝟙` with
  `hυ : Λ(ε_Q) ≫ eApp Λ e 𝟙 ≫ Q(u) = υ ≫ ε_Q`, where `ε_Q` is the unit
  comparison of the localization functor `Q`.

Results:

* `unit_paste`, `unit_transfer`, `cone_paste`: pastings of commutative
  diagrams in a monoidal category (see the docstrings), used in the proofs
  below.
* `derivedConeTensorHom_unit_hom₃_kInjective I`: for a K-injective complex
  `I`, the third component of `derivedConeTensorHom t Λ e` at `(Q I, 𝟙)`,
  followed by the map of derived cone triangles of the right unitor of
  `Q I`, is `T(Q I)₃ ◁ υ` followed by the right unitor.
* `derivedConeTensorHom_unit_hom₃ X`: the same unit law for every object `X`
  of the derived category.

This unit law is used for the twists of the vanishing cycles of strict charts
by trivialized complexes (modules
`Langlands.CategoryTheory.DerivedConeTensorTrivialization` and
`Langlands.Correspondence.Laumon.VanishingBaseLineTrivialization`).

## Proof

`unit_paste`, `unit_transfer` and `cone_paste` are proved by rewriting with
their hypotheses, the exchange law and naturality of the right unitor.

`derivedConeTensorHom_unit_hom₃_kInjective` is `unit_paste` with `P₀` the unit
complex viewed as a K-flat complex, and with these morphisms:

* `θP`, the third component of `derivedConeTensorHom` at `(Q I, Q P₀)`;
* `n` and `m`, the maps of cone triangles of `Q I ◁ ε_Q` and of the
  tensorator `μ_Q(I, 𝟙)`;
* `mi`, the map of cone triangles of the inverse of `μIsoKFlat I P₀`;
* `r`, the map of cone triangles of `Q(ρ_I)`;
* `eA`, `eApp Λ e P₀`;
* `f`, the component `facApp τ I` identifying the derived cone triangle at
  `Q I` with the cone of `τ` on `I`;
* `c`, the third component of `chainConeTensorHom t I P₀`;
* `k`, the third component of `tensorMappingConeTriangleHom` of `τ_I` and the
  unit complex;
* `q`, `Q` of the map of mapping cones of the right unitors;
* `cu`, the third component of `coneUnitApp τ I`.

The seven hypotheses of `unit_paste` hold as follows:

1. Naturality of `derivedConeTensorHom` in the second variable along `ε_Q`.
2. The right unitality of `Q` at `I`, transported by `T`.
3. `derivedConeTensorHom_app_app`, which describes `derivedConeTensorHom` at a
   K-injective and a K-flat complex.
4. `μIsoKFlat` is an isomorphism.
5. `cone_paste` applied to three facts: the naturality `coneUnitApp_naturality`
   of `coneUnitApp` along `ρ_I`; the equation of maps of mapping cones from
   `triangleMap_comp_eq`, whose inputs are the commutation `t.comm`,
   naturality of `τ`, `mapBifunctorMap_interchange`, `rightUnitor_comm` and
   the unit laws `ha`, `hb`; and the naturality
   `tensorMappingConeTriangleHom_naturality_right` in the second variable
   along `u`. The middle fact is transported by `Q.mapTriangle`, and the
   kernel-checked `kexact` (module `Langlands.Tactic.KernelCongr`) converts it
   to the form `cone_paste` needs.
6. `tensorMappingConeTriangleHom_unit_hom₃` (module
   `Langlands.CategoryTheory.MappingConeTensorUnit`).
7. `facApp ≫ coneUnitApp = 𝟙`, from
   `DerivedCone.derivedConeTriangleUnit_app_of_isKInjective` and the
   factorization isomorphism `DerivedCone.derivedConeTriangleFac`.

The compatibility needed for `υ` is the hypothesis `hυ`.

For `derivedConeTensorHom_unit_hom₃`, every object `X` is isomorphic to
`Q I` for a K-injective `I`, since `KInjectives.ι ⋙ Q` is essentially
surjective (`Localization.essSurj`). Fix such an isomorphism `φ`. The unit law
transfers from `Q I` to `X` by `unit_transfer` along the isomorphism of third
vertices `T(φ)₃`, using naturality of `derivedConeTensorHom` in the first
variable and naturality of the right unitor along `φ` (the latter converted
with `kexact`).
