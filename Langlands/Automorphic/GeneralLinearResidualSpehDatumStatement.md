# The cuspidal data of the residual spectrum of `GL_n` are of Speh type

The module `Langlands.Automorphic.GeneralLinearResidualSpehDatumStatement` states two
propositions in the namespace `Langlands.Automorphic.DiscreteHeckeIsolation`:

- `GeneralLinearResidualSpehDatumStatement`: every finite-place cuspidal datum of a realization
  of a noncuspidal discrete summand of `L²([GL_{r+1}])` is of Speh type, as a multiset of
  cuspidal classes;
- `GeneralLinearResidualSpehCuspidalSupportReductionStatement.{uV}`: the implication from
  `GeneralLinearResidualSpehDatumStatement` to `GeneralLinearResidualSpehCuspidalSupportStatement.{uV}`
  (module `Langlands.Automorphic.GeneralLinearResidualSpehCuspidalSupportStatement`).

The module contains no proof and defines nothing else.

## `GeneralLinearResidualSpehDatumStatement`

The hypotheses on the summand are those of `GeneralLinearResidualSpehCuspidalSupportStatement`:

- a number field `F : Type` with compact additive adele quotient and a natural number `r`;
- an irreducible closed invariant subspace `P` of canonical `L²([GL_{r+1}])` for
  `canonicalL2RightAction` (`Langlands.Analysis.IsIrreducibleSubrepresentation`);
- the condition that `P` is not contained in the full almost-everywhere cuspidal subspace
  `canonicalFullAEL2CuspidalSubmodule`;
- an irreducible automorphic operator subquotient `Q : IrreducibleOperatorSubquotient F r` and a
  complex-linear map `j` with `IsCanonicalL2SummandRealization P Q j`: the forms of `Q` have
  their `L²` classes in `P`, injectively and with dense image.

The further hypothesis is an arbitrary finite-place cuspidal datum of `Q`:

- `k`, ranks `n : Fin k → ℕ` with `hn : ∑ i, (n i + 1) = r + 1`;
- actual cuspidal realizations `T i : CuspidalOperatorRealization F (n i)` of `GL_{n i + 1}`;
- spectral presentations `T₀ i : CuspidalSpectralPresentation.{0, 0} (T i)` with irreducible
  admissible finite local components, `h i : HasIrreducibleAdmissibleComponents (T₀ i)`;
- `IsFiniteInducedConstituent hn T₀ h Q` (`Langlands.Global`): at every finite place `v` an
  irreducible admissible representation of `GL_{r+1}(F_v)` is a subquotient of the normalized
  induced representation of the local components of the `T₀ i` from the standard upper block
  parabolic and embeds into the restriction of `Q` to `GL_{r+1}(F_v)`, and it is spherical for
  `v` outside a finite set.

The conclusion is that there are `m > 1`, `d` and an actual cuspidal realization
`S : CuspidalOperatorRealization F d` with `CuspidalPairPoles.IsTrivialOnSplitCentre S` such
that the positive-rank cuspidal classes of the datum, counted with multiplicity, are those of
the `m` twists of `S` in the Speh order:

```
Finset.univ.val.map (fun i => (⟨n i, (T i).isoClass⟩ : PositiveRankCuspidalClass F)) =
  Finset.univ.val.map (fun i : Fin m =>
    (⟨d, (S.heckeDeterminantTwist (spehBlockCharacter F m i)).isoClass⟩ :
      PositiveRankCuspidalClass F))
```

So `k = m`, and after a permutation of the blocks `n i = d` and `T i` is equivalent to the
twist of `S` by `spehBlockCharacter F m i = ‖·‖ ^ ((m + 1)/2 - (i + 1))`
(`GeneralLinearResidualSpehConstituentStatement`), that is, the data are
`σ ‖det‖^{(m-1)/2}, …, σ ‖det‖^{(1-m)/2}` for the cuspidal representation `σ` of `S`.

The conclusion concerns only the classes `(T i).isoClass`; the presentations `T₀ i` serve to
read the local components in `IsFiniteInducedConstituent`. They are taken in the universe
`.{0, 0}`, which is the universe of the presentations produced by the existence theorem
`Langlands.Global.cuspidalSupportExistence` for a number field `F : Type`.

The proposition asks that *every* datum of `Q` be of Speh type, while
`GeneralLinearResidualSpehCuspidalSupportStatement` asks for *one* datum of Speh type in the Speh
order. Given the uniqueness of the finite-place cuspidal support up to a permutation of the
blocks (`Langlands.Global.CuspidalSupportUniquenessStatement`, Getz–Hahn, Corollary 10.7.3,
which the Library proves as `Langlands.Global.cuspidalSupportUniqueness_of_rigidity` applied
to `Langlands.Global.cuspidalInducingDataRigidity`), the two forms say the same thing: the
classes of one datum determine those of every other datum.

## `GeneralLinearResidualSpehCuspidalSupportReductionStatement.{uV}`

This is the implication

```
GeneralLinearResidualSpehDatumStatement → GeneralLinearResidualSpehCuspidalSupportStatement.{uV}
```

at every carrier universe `uV`. Mathematically it goes as follows. The existence theorem
`Langlands.Global.cuspidalSupportExistence` gives some finite-place cuspidal datum of `Q`, with
presentations in the universe `.{0, 0}`. By `GeneralLinearResidualSpehDatumStatement` its
classes are the `m` twists of one `S` with `m > 1`. A permutation of the blocks does not change
the composition factors of the local normalized induced representations
(`Langlands.Parabolic.WholeLeviConjugacyProof.permutedProducts`), so the datum may be put in
the Speh order. Equivalent cuspidal realizations have equivalent local components, so the
blocks may be replaced by the twists `Q₀.heckeDeterminantTwist (spehBlockCharacter F m i)` of
one presentation `Q₀` of `S` with irreducible admissible components and carrier universe `uV`.

## Mathematical source

Mœglin and Waldspurger work in `L²` of `GL(N)` over a global field with a fixed unitary central
character `ξ` (Introduction, p. 605). Langlands decomposes this space as the direct sum of the
spaces `L²_χ` of functions with cuspidal support in `χ`, where `χ` runs over the classes of pairs
`(M, V)`: `M` a standard Levi subgroup, `V` an irreducible unitary cuspidal representation of
`M`, and two pairs are equivalent when one is conjugate to the other twisted by
`|det|^{s_1} ⊗ ⋯ ⊗ |det|^{s_m}`. The set `X⁰` consists of the classes containing a pair with
`m` equal blocks `V_1 = ⋯ = V_m`. The Théorème (p. 606) says:

- (i) `L²_χ` contains no discrete spectrum unless `χ ∈ X⁰`;
- (ii) for `χ ∈ X⁰` the discrete part of `L²_χ` is the sum of the representations `J(V)`, the
  unique irreducible quotients of the induced representations `I(V, s)` at
  `s = ((m - 1)/2, …, (1 - m)/2)` (§I.11); over a number field it is irreducible.

The proof deduces the spectral decomposition of §II.3 (Théorème and Corollaire, p. 649) from
the decomposition of the scalar product (Proposition of §II.2), proved in Section III by the
residue analysis of Eisenstein series. The discrete part of `L²_χ` is the sum of the pieces
`L_{p}` with a one-point parameter space, those with a single interval of length `m` (end of
§II.3, p. 649). In §II.3 (p. 647) the local component at every place `v` of the residual
representation is `J(π_v, (1 - m)/2, (m - 1)/2)`, the image of the normalized intertwining
operator on the representation induced from `π_v[(m-1)/2] ⊗ ⋯ ⊗ π_v[(1-m)/2]` (§I.11,
p. 640), hence a quotient of that local induced representation. At almost every place the
normalized operator is the identity on the spherical vector, so this component is spherical.

Getz–Hahn, Theorem 10.8.1 and (10.36), state the result on `L²([GL_n])` with the split centre
`A_{GL_n}` divided out: a noncuspidal irreducible summand is a Speh representation `(σ, m)`
with `m > 1` and `m d = n`, for a cuspidal representation `σ` of `A_{GL_d} \ GL_d(𝔸_F)`. The rank
`d` of the source is `d + 1` here, and the condition on `A_{GL_d}` is `IsTrivialOnSplitCentre`.

The proposition `GeneralLinearResidualSpehDatumStatement` combines this with the structure of
`Q`, as in `GeneralLinearResidualSpehCuspidalSupportStatement`. The map `j` identifies `Q` with
the `K`-finite vectors of `P`, which are irreducible (Getz–Hahn, Theorem 6.6.2). By Flath's
theorem the local components of `Q` are those of the residual representation, so the data
`σ ‖det‖^{(m-1)/2}, …, σ ‖det‖^{(1-m)/2}` are a finite-place cuspidal support of `Q` in the sense
of Langlands, Proposition 2. By the uniqueness of the cuspidal support (Getz–Hahn,
Corollary 10.7.3, from Jacquet–Shalika, Theorem (4.4)), every other finite-place cuspidal datum
of `Q` has the same multiset of classes.

The exact multiset equality thus comes from two results together: part (ii) of the Théorème
with §II.3 supplies one finite-place cuspidal datum of Speh type, and Jacquet–Shalika,
Theorem (4.4), identifies the multiset of classes of any other datum with it. Part (i) of the
Théorème alone does not give it. Its classes `χ` are taken modulo independent determinant norm
twists of the blocks, so it only says that `L²_χ` has no discrete spectrum for `χ ∉ X⁰`. For
example, for `GL_2` with trivial central character the pairs `(1, 1)` and
`(|·|^{it}, |·|^{-it})`, `t ≠ 0` real, lie in the same class of `X⁰`.

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup.
  22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`, SHA-256
  `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`, Introduction and Théorème,
  pp. 605–606 (PDF pp. 2–3); `J(π, a, b)`, §I.11, p. 640 (PDF p. 37); local components of the
  residual representations, §II.3, p. 647 (PDF p. 44); Théorème and Corollaire of §II.3,
  p. 649 (PDF p. 46); Section III, pp. 649–664 (PDF pp. 46–61).
- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*, Springer, 2024.
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`, Theorem 6.6.2,
  pp. 170–171 (PDF pp. 184–185); Theorem 10.7.1 and Corollary 10.7.3, pp. 286–287
  (PDF pp. 298–299); §10.8, Theorem 10.8.1 and (10.36), pp. 289–290 (PDF pp. 301–302).
- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic forms
  II*, Amer. J. Math. 103 (1981). `jacquet-shalika-1981-euler-ii`, SHA-256
  `4d3f68841a558631a1624482d497665c2b52059bb9e0b7333948b8d1610b57d8`, Theorem (4.4), p. 809
  (PDF p. 34).
- R. P. Langlands, *On the notion of an automorphic representation. A supplement to the
  preceding paper*, in *Automorphic Forms, Representations and L-Functions*, Proc. Sympos. Pure
  Math. 33, part 1, 1979, pp. 203–207. `langlands-1979-notion-automorphic-representation`,
  SHA-256 `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`, Proposition 2,
  p. 204 (PDF p. 199).
- D. Flath, *Decomposition of representations into tensor products*, in the same volume,
  pp. 179–183. `flath-1979-tensor-products`, SHA-256
  `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`, Theorem 4, p. 182
  (PDF p. 178 of the volume).
