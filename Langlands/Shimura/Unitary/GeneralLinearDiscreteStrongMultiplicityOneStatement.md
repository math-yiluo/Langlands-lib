# Strong multiplicity one for the discrete spectrum of `GL_n`

This module states one proposition,
`Langlands.Shimura.HarrisClozel.GeneralLinearDiscreteStrongMultiplicityOneStatement`.
It is the strong multiplicity one theorem for the discrete spectrum of
`GL_{r+1}` over a number field, due to Jacquet–Shalika and
Mœglin–Waldspurger, in the form recalled by Badulescu 2008, §4.4, and proved
there as Proposition 4.1. It is put in the form used by the Library's canonical
`L²`: two closed irreducible summands of `L²([GL_{r+1}])` whose finite local
constituents agree at almost all finite places are isometrically equivalent.
The module contains no proof.

The proposition has the same shape as `DivisionStrongMultiplicityOneStatement`
(module `Langlands.Shimura.Unitary.DivisionStrongMultiplicityOneStatement`),
with the unit group scheme of a division algebra replaced by the group scheme
`GL_{r+1}`.

## Statement

Let

- `F : Type` be a number field and `r : ℕ`;
- `G := GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)`
  be the general linear group scheme `GL_{r+1}` over `F` (module
  `Langlands.GroupScheme.GeneralLinear`);
- `hCST : CentralSplitTorusCharacterStatement.{0}` and
  `hG : IsConnectedReductive G` be the two hypotheses on which the canonical
  quotient `L²` is built (module
  `Langlands.Global.AdelicRestrictionSplitCentreCanonical`). The second is
  supplied for `GL_{r+1}` by `isConnectedReductive_generalLinear` (module
  `Langlands.GroupScheme.Reductive.GeneralLinear`), but the proposition takes it
  as a hypothesis, as `DivisionStrongMultiplicityOneStatement` does;
- `T` and `T'` be subrepresentations of `canonicalL2RightAction F G hCST hG`,
  the right regular representation of `G(𝔸_F)` on
  `L²([G]) = L²(A_G G(F) \ G(𝔸_F))` for `canonicalMeasure F G`, with
  `IsClosedIrreducible T` and `IsClosedIrreducible T'` (nonzero, closed, and
  with no proper nonzero closed invariant subspace; module
  `Langlands.Shimura.Unitary.HarrisClozelGlobalJLStatement`).

Suppose there is a finite set `bad` of finite places of `F` such that at every
finite place `p ∉ bad` there are representations `τ` and `τ'` of
`PlaceGroupPoints F G (.inr p) = GL_{r+1}(F_p)` with

- `IsFiniteConstituent T.toRepresentation p X τ`,
- `IsFiniteConstituent T'.toRepresentation p X' τ'`, and
- `τ ≃ τ'` (a `Representation.Equiv`).

`IsFiniteConstituent` (module
`Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityStatement`) asks that
the local representation be irreducible and admissible (in particular smooth)
and that it embed equivariantly into the restriction of the global
representation along `AdelicGroupPoints.ofPlace`.

Then there is a `Representation.Equiv` from `T.toRepresentation` to
`T'.toRepresentation`, a `ℂ`-linear equivalence intertwining the actions of
`G(𝔸_F)`, which is an isometry for the `L²` norm.

All fields and local carriers are in `Type 0` (`ModuleCat.{0} ℂ`).

The module also declares two private local instances, that the scheme of
`GL_{r+1}` over `F` is affine (`isAffine_groupScheme`) and locally of finite
type over `F` (from the smoothness in `isConnectedReductive_generalLinear`).
They are needed to elaborate `IsFiniteConstituent` and the canonical `L²` for
this group scheme, and they are not visible outside the module.

## Source

- A. I. Badulescu, *Global Jacquet–Langlands correspondence, multiplicity one
  and classification of automorphic representations*, Invent. Math. 172
  (2008), 383–438 (`badulescu-2008-global-jl`).
  - §4, printed pp. 408–409 (LaTeX source `0704.2920.tex`, lines 1636–1720),
    with `D = F` (the groups `G_n = GL_n`, §4.3): for a unitary character `ω`
    of the centre `Z(𝔸)` trivial on `Z(F)`, `R_ω` is the right regular
    representation on `L²(Z(𝔸) G_n(F) \ G_n(𝔸); ω)`, and a *discrete series*
    is an irreducible subrepresentation of some `R_ω`; it is a restricted
    Hilbert tensor product of irreducible unitary local components `π_v`,
    determined up to isomorphism (Flath). `DS_n` is the set of discrete
    series of `G_n(𝔸)`.
  - §4.4, printed p. 410 (lines 1795–1804): the strong multiplicity one
    theorem for `G_n`: two discrete series `π`, `π'` of `G_n(𝔸)` with
    `π_v = π'_v` for almost all places `v` are equal.
  - Proposition 4.1, printed p. 411 (lines 1833–1842), with `k_1 = k_2 = 1`:
    if `σ, τ ∈ DS_n` have equal local components at almost all finite places,
    then `σ = τ`. Its proof combines Jacquet–Shalika, Theorem 4.4, with the
    Mœglin–Waldspurger classification of the discrete spectrum.
- H. Jacquet and J. A. Shalika, *On Euler products and the classification of
  automorphic forms II*, Amer. J. Math. 103 (1981), 777–815
  (`jacquet-shalika-1981-euler-products-ii`), (4.4) Theorem, printed p. 809
  (PDF p. 34), with the setting on p. 808: if the representations induced from
  cuspidal data `(σ, P)` and `(τ, Q)` have the same unramified component at
  every place outside a finite set containing the infinite places, then the
  pairs `(σ, P)` and `(τ, Q)` are associate.
- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
  École Norm. Sup. (4) 22 (1989), 605–674
  (`moeglin-waldspurger-1989-residual-spectrum`), Théorème, printed p. 606:
  over a number field, the intersection of the discrete spectrum with the
  part of `L²` of a given cuspidal datum is zero or irreducible.
- D. Flath, *Decomposition of representations into tensor products*, Proc.
  Sympos. Pure Math. 33, part 1 (1979), 179–183
  (`flath-1979-tensor-products`), Theorem 4, printed p. 182: factorization of
  an irreducible unitary representation of `G(𝔸)` into a restricted Hilbert
  tensor product of irreducible unitary local factors, unique up to
  isomorphism.

## Derivation from the source

The proposition is Badulescu's Proposition 4.1 with `k_1 = k_2 = 1` and
`n = r + 1` (the strong multiplicity one theorem of §4.4), read through the same
identifications as in the Markdown page of `DivisionStrongMultiplicityOneStatement`,
whose steps 2, 3 and 5 apply verbatim with `A^×` replaced by `GL_{r+1}`.

1. **`T` is a discrete series.** For `G = GL_{r+1}` the group `A_G` is the
   group of positive real scalars embedded diagonally at the infinite places,
   and `Z(𝔸) / A_G Z(F) = 𝔸_F^× / ℝ_{>0} F^×` is compact. By Schur's lemma
   the centre acts on `T` by a unitary character `ω`, trivial on `Z(F)` and
   `A_G`, and integration over the compact fibres of
   `A_G G(F) \ G(𝔸) → Z(𝔸) G(F) \ G(𝔸)` identifies `T`, up to a fixed
   positive multiple of the norm, with a closed irreducible subrepresentation
   of `R_ω`: a discrete series `π` in Badulescu's sense. Likewise `T'` gives
   `π'`.
2. **Finite constituents are the local components.** At a finite place `p`,
   writing `T ≅ π_p ⊗̂ H'` (Flath), the smooth vectors of `T` for `G(F_p)` form
   a direct sum of copies of the irreducible smooth representation `π_p^∞`, so
   every finite constituent of `T` at `p` is isomorphic to `π_p^∞`, and
   `π_p^∞` is one. An irreducible unitary representation of `GL_{r+1}(F_p)` is
   determined up to isomorphism by its smooth vectors. The hypothesis therefore
   says that `π_p ≅ π'_p` at every finite place `p ∉ bad`.
3. **Strong multiplicity one.** Proposition 4.1 with `k_1 = k_2 = 1` gives
   `π = π'` as discrete series, that is `T` and `T'` are isomorphic
   representations of `G(𝔸_F)`. (In the proof of Proposition 4.1, Theorem 4.4
   of Jacquet–Shalika identifies the cuspidal supports of `π` and `π'`, and the
   Mœglin–Waldspurger classification shows that the cuspidal support
   determines a discrete series.)
4. **Conclusion.** An isomorphism of irreducible unitary representations can be
   rescaled to a unitary one, since the invariant inner product on an
   irreducible unitary representation is unique up to a positive scalar. The
   rescaled map is a linear isometric equivalence `T ≃ T'` intertwining the
   actions of `G(𝔸_F)`.

## Choices in the formulation

- The proposition covers the whole discrete spectrum, residual summands
  included, not only the cuspidal one. This is the form needed for the unit
  group of a division algebra: the global Jacquet–Langlands map of Badulescu's
  Theorem 5.1(a) can take a cuspidal representation of `A^×` to a residual
  discrete series of `GL_{r+1}` (for instance, when `r ≥ 1`, the trivial
  representation of `A^×(𝔸)` goes to the trivial representation of
  `GL_{r+1}(𝔸)`, whose local components agree with it at the split places). The module
  `Langlands.Global.Factors.CuspidalStrongMultiplicityOneStatement` states the
  cuspidal case for cuspidal realizations of `GL_{r+1}`.
- The conclusion is an isometric equivalence, not the equality `T = T'`;
  equality would also need multiplicity one for the discrete spectrum, which
  the proposition neither states nor needs.
- The local hypothesis is stated with `IsFiniteConstituent` at finite places
  only, exactly as in `DivisionStrongMultiplicityOneStatement`. The finitely
  many infinite places are among the places excluded in the source.
- The rank is written `r + 1`, so the group is never `GL_0`.
- No compactness of the adele quotient of `F` is assumed: the proposition is
  stated for every number field.

## Boundary

This module states the proposition and does not prove it. It does not state
the theorem of Jacquet–Shalika, the Mœglin–Waldspurger classification, or the
factorization of `T` into local components; these appear only in the
derivation above.
