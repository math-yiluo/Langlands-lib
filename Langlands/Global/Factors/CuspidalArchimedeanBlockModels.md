# Block models of the archimedean place factors of cuspidal realizations

Module `Langlands.Global.Factors.CuspidalArchimedeanBlockModels`, namespace
`Langlands.Automorphic.CuspidalOperatorRealization`.

## Setting

`F` is a number field with `[CompactSpace (AdeleQuotient F)]`, `r : ℕ`, and
`T : CuspidalOperatorRealization F r` is a cuspidal realization of `GL_{r+1}`. Write
`D = T.placeDensityModels`. For each infinite place `i : InfinitePlaceFamily.Index F` (a real
place `.inl v` or a complex place `.inr v`), `D.subspace i` is an irreducible admissible
subspace of `T.Space` for the compact and Lie actions of `T` at `i`, with the restricted
actions `D.sourceCompact i` and `D.sourceLie i`. Write `A = T.finiteInfiniteDecomposition`,
whose finite part has the carrier `A.finite.toSubmodule`. The subspaces `D.subspace i` are the
infinite factors of the place tensor decomposition

`T.allPlaceTensorEquiv : A.finite.toSubmodule ⊗[ℂ] (⨂[ℂ] i, D.subspace i) ≃ₗ[ℂ] T.Space`

of module `Langlands.Automorphic.CuspidalPlaceTensorDecomposition`, whose theorems
`fullTensorEquiv_compact` and `fullTensorEquiv_lie` say that the place actions of `T` act on
the `i`-th tensor slot through `D.sourceCompact i` and `D.sourceLie i`.

At a real place the compact group is `O(r + 1) = Matrix.unitaryGroup (Fin (r + 1)) ℝ` and the
Lie algebra is `ℂ ⊗_ℝ 𝔤𝔩_{r+1}(ℝ)`. At a complex place they are
`U(r + 1) = Matrix.unitaryGroup (Fin (r + 1)) ℂ` and `ℂ ⊗_ℝ 𝔤𝔩_{r+1}(ℂ)`. Here `F_v` is
identified with `ℂ` as in the complex place actions of `T` (`complexPlaceCompactRepresentation`,
`complexPlaceLieAction`). The source actions on `D.subspace (.inr v)` are restrictions of
these actions, so no further identification is made in this module.

For a block `b : Block 𝕜 (r + 1)` (`𝕜 = ℝ` or `ℂ`, module
`Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`), `b.KFinite` is the space
of its `K`-finite functions. `b.gkRep k` is right translation by `k ∈ K`. `b.gkLie X` is the
complex-linear extension of the right derivative to `X ∈ ℂ ⊗_ℝ 𝔤𝔩_{r+1}(𝕜)`. The blocks used
here are `realStandardBlock (r + 1) ds` and `complexStandardBlock (r + 1) ds _ _`, the real and
complex standard modules of a list `ds` of archimedean blocks or characters, from module
`Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedDiscreteProductPresentation`.

## Main results

- **B1, `exists_realPlaceBlockModel T v`.** For every real place `v` there is
  `ds : List RealBlock` such that
  - `T.realization.HasRealPlaceParameter v ds`;
  - `(realStandardBlock (r + 1) ds).IsIrreducibleAdmissible`;
  - there is a `ℂ`-linear equivalence
    `e : (realStandardBlock (r + 1) ds).KFinite ≃ₗ[ℂ] D.subspace (.inl v)` with
    `e (gkRep k f) = D.sourceCompact (.inl v) k (e f)` for all `k ∈ O(r + 1)` and
    `e (gkLie X f) = D.sourceLie (.inl v) X (e f)` for all `X ∈ ℂ ⊗_ℝ 𝔤𝔩_{r+1}(ℝ)`.
- **B2, `exists_complexPlaceBlockModel T v`.** For every complex place `v` there are
  `ds : List ComplexCharacterData` and `hp : T.realization.HasComplexPlaceParameter v ds` such
  that `complexStandardBlock (r + 1) ds r.succ_pos hp.1` is irreducible and admissible, and
  there is a `ℂ`-linear equivalence from its compact-finite functions onto
  `D.subspace (.inr v)` carrying `gkRep k` to `D.sourceCompact (.inr v) k` for every
  `k ∈ U(r + 1)`, and `gkLie X` to `D.sourceLie (.inr v) X` for every
  `X ∈ ℂ ⊗_ℝ 𝔤𝔩_{r+1}(ℂ)`. The proof `hp.1 : ds.length = r + 1` is the length condition
  required by `complexStandardBlock`. The block does not depend on the choice of these proofs.

Both theorems hold for every `F`, `r`, `T` and `v` as above, with no further hypotheses. The
equivalence intertwines the full complexified Lie action. Its value on a real direction
`1 ⊗ₜ X` is the right derivative along `X` (`kFiniteLie_one_tmul_apply_coe`).

## Supporting declarations

For a real place parameter `hp : T.realization.HasRealPlaceParameter v ds`:

- `isIrreducibleAdmissible_realStandardBlock T v hp`: the real standard block of `ds` is
  irreducible and admissible.
- `realPlaceBlockEquiv T v hp : (realStandardBlock (r + 1) ds).KFinite ≃ₗ[ℂ]
  D.subspace (.inl v)`: the block model equivalence.
- `realPlaceBlockEquiv_gkRep`, `realPlaceBlockEquiv_gkLie`: its compact and complexified Lie
  covariance.
- `realPlaceBlockEquiv_rightTranslation`, `realPlaceBlockEquiv_rightDerivative`: the same
  covariance written with the functions themselves. The right translate of `f` by
  `Unitary.toUnits k` lies in the compact-finite functions and is carried to
  `D.sourceCompact (.inl v) k (e f)`. The right derivative of `f` along
  `X ∈ 𝔤𝔩_{r+1}(ℝ)` lies in the compact-finite functions and is carried to
  `D.sourceLie (.inl v) (1 ⊗ₜ X) (e f)`. This is the form of the covariance in
  `HasRealPlaceParameter`.

For a complex place parameter `hp : T.realization.HasComplexPlaceParameter v ds` the module has
the same declarations with `complex` in place of `real`, the block
`complexStandardBlock (r + 1) ds r.succ_pos hp.1`, `U(r + 1)` and `𝔤𝔩_{r+1}(ℂ)`.

## Proof

1. **Irreducibility.** The `(𝔤, K)`-module `(gkRep, gkLie)` of `realStandardBlock (r + 1) ds`
   is by definition `kFiniteRep`/`kFiniteLie` of `realStandardModule (r + 1) ds`, which is
   `(realStandardRep (r + 1) ds, realStandardLie (r + 1) ds)`. For a real place parameter of
   `T` this module is irreducible by `T.isIrreducibleRealStandard v ds hp`, the real half of
   `cuspidalArchimedeanStandardIrreducible` (module
   `Langlands.Automorphic.CuspidalArchimedeanComponentIrreducibleProof`). In the complex case,
   `complexStandardBlock` has the space `complexStandardModule (r + 1) ds`, whose
   `(𝔤, K)`-module is `(complexStandardRep (r + 1) ds, complexStandardLie (r + 1) ds)`, and
   `T.isIrreducibleComplexStandard v ds hp` applies.
2. **Admissibility.** `archimedeanStandardAdmissible` (module
   `Langlands.Automorphic.ArchimedeanStandardAdmissibleProof`) proves admissibility of
   `realStandardRep n ds` and `complexStandardRep n ds` for every `n` and `ds`.
3. **The equivalence.** The Library's `CuspidalBlockInduction.realStandardCoefficientEquiv T v
   hp` (module `Langlands.Global.Factors.CuspidalBlockStandardCoefficients`) is an equivalence
   of representations of the free monoid on `O(r + 1) ⊕ (ℂ ⊗_ℝ 𝔤𝔩_{r+1}(ℝ))`
   (`gkFreeRepresentation`, module `Langlands.Automorphic.LocalComponentEmbeddingReduction`).
   Its source is the standard module of `ds` and its target is
   `(D.subspace (.inl v), D.sourceCompact (.inl v), D.sourceLie (.inl v))`. A generator
   `k` of the free monoid acts by the compact action and a generator `X` by the Lie action.
   `realPlaceBlockEquiv` is its underlying linear equivalence. `realPlaceBlockEquiv_gkRep` and
   `realPlaceBlockEquiv_gkLie` are its intertwining property at the generators
   `FreeMonoid.of (Sum.inl k)` and `FreeMonoid.of (Sum.inr X)`. The complex case uses
   `complexStandardCoefficientEquiv` in the same way.

   The Library constructs that equivalence as follows. The parameter gives an injective
   compact- and Lie-equivariant map of the standard module into `T.Space`. By complex
   linearity, equivariance for the real directions `1 ⊗ₜ X` extends to all of
   `ℂ ⊗_ℝ 𝔤𝔩_{r+1}`. `T.Space` is isotypic at the place for its irreducible stable subspace
   `D.subspace (.inl v)` (`isRealPlaceIsotypic_restrict`, module
   `Langlands.Automorphic.PlaceComponentIsotypy`). The isotypic embedding theorem then gives a
   nonzero intertwiner from the irreducible standard module to that factor, and an intertwiner
   between irreducible modules is bijective.
4. **Function-level covariance.** `gkRep k f` is the subtype element whose function is the right
   translate of `f` by `Unitary.toUnits k`, so `realPlaceBlockEquiv_rightTranslation` takes its
   membership proof. By `kFiniteLie_one_tmul_apply_coe` the function of `gkLie (1 ⊗ₜ X) f` is the
   right derivative of `f` along `X`. This gives the membership of the right derivative, and the
   two subtype elements are equal by `Subtype.ext`, giving
   `realPlaceBlockEquiv_rightDerivative`.
5. **Existence.** Real place parameters exist at every real place by `realCuspidalParameters`
   (module `Langlands.Global.Factors.CuspidalSupportRealParameterBridge`). Complex place
   parameters exist at every complex place by `exists_cuspidalComplexPlaceParameter` (module
   `Langlands.Global.Factors.CuspidalArchimedeanParameterPartial`). B1 and B2 combine these with
   steps 1–3.

   Both existence theorems build the parameter map in two steps. First,
   `cuspidalArchimedeanGenericComponentBridge`, applied to the place-component theorem
   `cuspidalArchimedeanIrreducibleAdmissibleComponent` and the Whittaker theorem
   `cuspidalArchimedeanWhittakerFunctional`, chooses an irreducible admissible generic stable
   subspace of `T.Space` at the place. Second, a local theorem gives an injective compact- and
   Lie-equivariant map from the `K`-finite functions of a standard module into that subspace.
   At a real place this is `realGenericStandardParameterReduction` with both of its premises
   proved. The Langlands classification in quotient form gives a nonzero intertwiner from a
   standard module whose blocks are ordered by non-increasing real parts of their exponents.
   The generic module is large (maximally faithful), and a nonzero intertwiner from such an
   ordered standard module to a large irreducible module is injective. At a complex place this
   is `complexGenericStandardParameter`, which shows that the generic module is large and then
   that every irreducible admissible large module has a standard-module parameter.
   `OperatorRealization.hasRealPlaceParameter_of_component` and
   `OperatorRealization.hasComplexPlaceParameter_of_component` compose the map from the
   standard module with the inclusion of the chosen subspace into `T.Space`.

The two equivalences are the underlying linear equivalences of the corresponding coefficient
equivalences. The theorems of the module use only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Sources

The module formalizes no new statement from the literature. It combines the following Library
results. The sources and exact locations are those cited by the Markdown of the modules that
prove them.

- **Place tensor decomposition** (`CuspidalOperatorRealization.allPlaceTensorEquiv`, with the
  irreducible admissible factors `placeDensityModels`). D. Flath, *Decomposition of
  representations into tensor products*, Proc. Sympos. Pure Math. 33, part 1 (1979),
  pp. 179–183, registered as `flath-1979-tensor-products` (Corvallis Part I PDF, SHA-256
  `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`). Theorem 3, p. 181
  (PDF p. 177), is the factorization of an irreducible admissible representation of `G(A)`.
  The archimedean factors are admissible `(𝔤_v, K_v)`-modules by the discussion on
  pp. 181–182 (PDF pp. 177–178). The uniqueness of the factors at the end of the proof of
  Theorem 1, p. 180 (PDF p. 176), rests on the fact that the restriction to one factor is
  isotypic. This is the isotypy used in step 3. R. P. Langlands, *On the notion of an automorphic
  representation. A supplement to the preceding paper*, same volume, pp. 203–207, registered as
  `langlands-1979-notion-automorphic-representation` (same PDF). p. 203 (PDF p. 198) writes a
  cuspidal representation as `σ = ⊗_v σ_v`, and Lemma 1 and its proof on the same page describe
  constituents as restricted tensor products of local constituents. J. R. Getz and H. Hahn,
  *An Introduction to Automorphic Representations* (2024), registered as
  `getz-hahn-2024-automorphic-representations` (SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`), Theorem 5.7.1
  (Flath), p. 152 (PDF p. 167), and the factorization (11.14)–(11.16) of a cuspidal
  representation over the places, pp. 300–301 (PDF pp. 311–312).
- **Existence of place parameters** (`realCuspidalParameters`,
  `exists_cuspidalComplexPlaceParameter`). The map is built in the two steps described in step 5
  of the proof.
  - *Global step: a generic irreducible admissible component.* The archimedean components of a
    cuspidal representation are irreducible admissible by Getz–Hahn, Lemma 6.3.6 and
    Theorem 6.3.7, p. 165 (PDF p. 179), with the proof on pp. 165–166. Every cuspidal representation of `GL_n` is globally generic: the
    global Whittaker function (11.6), p. 297 (PDF p. 308), is nonzero because of the Whittaker
    expansion of Theorem 11.3.6, p. 298 (PDF p. 309). The local components of a globally
    generic representation are generic (p. 297 and Exercise 11.3).
  - *Local step: a standard module embeds in the component.* The Langlands classification of
    irreducible admissible representations as unique irreducible quotients of standard modules
    is Knapp 1994, Theorem 1(a)–(b), p. 400 (PDF p. 410), for `GL_n(ℝ)`, and Theorem 4(a)–(b),
    p. 405 (PDF p. 415), for `GL_n(ℂ)`. At a real place the Library orders the blocks by
    non-increasing real parts `Re t_j` of their determinant exponents. This is the chamber
    condition for its left-equivariant standard modules. Knapp's printed condition (2.5)
    compares `n_j⁻¹ Re t_j` instead, and `RealGenericParameterReduction.md` explains the
    correction. A generic irreducible module with an infinitesimal character is maximally
    faithful (large) by B. Kostant, *On Whittaker vectors and representation theory*, Invent.
    Math. 48 (1978), Theorem 3.9, p. 142 (PDF p. 42). For a large irreducible module the standard
    module of its Langlands quotient is irreducible by D. Vogan, *Gelfand–Kirillov dimension for
    Harish-Chandra modules*, Invent. Math. 48 (1978), Theorem 6.2, p. 89 (PDF p. 15), with the
    proof of (a) ⇒ (f) on p. 93 (PDF p. 19). This is why the map from the standard module is
    injective. Both papers are in the registered folder
    `provided-7fc98c3cf1cf4a28ee355a474ea2850645ab4bb5a37e25028414c938744c0cdf`.
- **Irreducibility of the standard module of a cuspidal component**
  (`isIrreducibleRealStandard`, `isIrreducibleComplexStandard`). Getz–Hahn, §11.4,
  pp. 300–302 (PDF pp. 311–313), displays (11.14)–(11.17), gives the irreducible local factors
  of a cuspidal representation. The irreducibility of the standard module of a place parameter
  is proved in the Library by its own argument. The ambient realization is isotypic at the
  place for its irreducible factor (the isotypy argument of Flath, proof of Theorem 1, p. 180
  (PDF p. 176), with Theorem 3 and its archimedean discussion, pp. 181–182 (PDF pp. 177–178)).
  The parameter embeds the standard module in it. The standard module has a nonzero vector that
  every compact-equivariant endomorphism scales, and the Library's isotypic irreducibility
  criterion turns these two facts into irreducibility. The construction of that vector from
  compact coefficients is internal to the Library.
- **Admissibility of standard modules** (`archimedeanStandardAdmissible`). A. W. Knapp,
  *Representation Theory of Semisimple Groups: An Overview Based on Examples* (1986), registered
  as `knapp-1986-representation-theory-semisimple-groups` (SHA-256
  `a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`), Proposition 8.4,
  p. 207 (PDF p. 221), with its proof and Remark (1), pp. 207–208 (PDF pp. 221–222), is the
  classical argument: for a linear connected reductive group, the representation parabolically
  induced from an irreducible unitary representation is admissible, with each `K`-type
  occurring at most `dim τ` times, by restriction to `K` and Frobenius reciprocity. The Library
  does not apply that result. It proves the same bound directly for its real and complex
  function models, including the disconnected group `GL_n(ℝ)` with `O(n)`. By the Iwasawa
  decomposition a function in the model is determined by its restriction to `K`, so evaluation
  at the identity embeds the `K`-intertwiners from a representation `τ` of degree `d` into the
  dual of `ℂ^d`. Getz–Hahn, p. 116 (PDF p. 131), defines admissible `(𝔤, K)`-modules.
