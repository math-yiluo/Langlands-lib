# The cuspidal support of the residual spectrum of `GL_n` at the finite places

The module `Langlands.Automorphic.GeneralLinearResidualSpehCuspidalSupportStatement` states the
proposition `GeneralLinearResidualSpehCuspidalSupportStatement.{uV}` in the namespace
`Langlands.Automorphic.DiscreteHeckeIsolation`. It contains no proof and defines nothing else.
It reads the residual spectrum theorem of Mœglin and Waldspurger through the cuspidal support
at the finite places (`Langlands.Global.IsFiniteInducedConstituent`).

## Statement

The hypotheses are those of `GeneralLinearResidualSpehConstituentStatement`, plus a realization
of the summand by automorphic forms:

- a number field `F : Type` with compact additive adele quotient and a natural number `r`;
- an irreducible closed invariant subspace `P` of canonical `L²([GL_{r+1}])` for
  `canonicalL2RightAction` (`Langlands.Analysis.IsIrreducibleSubrepresentation`);
- the condition that `P` is not contained in the full almost-everywhere cuspidal subspace
  `canonicalFullAEL2CuspidalSubmodule`;
- an irreducible automorphic operator subquotient `Q : IrreducibleOperatorSubquotient F r`
  and a complex-linear map `j` with `IsCanonicalL2SummandRealization P Q j`
  (`GeneralLinearCanonicalSummandRealizationStatement`). The forms of `Q` therefore have their
  `L²` classes in `P`, injectively and with dense image.

The conclusion is that there are the following data:

- `m > 1` and `d` with `hmd : ∑ i : Fin m, (d + 1) = r + 1`, that is `m (d + 1) = r + 1`;
- an actual cuspidal realization `S` of `GL_{d+1}` with `CuspidalPairPoles.IsTrivialOnSplitCentre S`;
- a spectral presentation `Q₀ : CuspidalSpectralPresentation.{0, uV} S` with irreducible
  admissible finite local components, `h : HasIrreducibleAdmissibleComponents Q₀`;

such that `Q` is a finite induced constituent of the `m` cuspidal data
`Q₀.heckeDeterminantTwist (spehBlockCharacter F m i)`, `i : Fin m`, all of rank `d + 1`:

```
IsFiniteInducedConstituent (m := fun _ => d) hmd
  (fun i => Q₀.heckeDeterminantTwist (spehBlockCharacter F m i))
  (fun i => Q₀.heckeDeterminantTwist_hasIrreducibleAdmissibleComponents
    (spehBlockCharacter F m i) h) Q
```

`spehBlockCharacter F m i` is `‖·‖ ^ ((m + 1)/2 - (i + 1))`
(`GeneralLinearResidualSpehConstituentStatement`), so the blocks are
`σ ‖det‖^{(m-1)/2}, …, σ ‖det‖^{(1-m)/2}` in this order, where `σ` is the cuspidal
representation of `S`. Unfolded, at every finite place `v` there is an irreducible admissible
representation `A_v` of `GL_{r+1}(F_v)` that is a subquotient of the normalized induced
representation `i(σ_v ‖det‖^{(m-1)/2}, …, σ_v ‖det‖^{(1-m)/2})` from the standard upper block
parabolic and embeds into the restriction of `Q` to `GL_{r+1}(F_v)`. For `v` outside a finite
set, `A_v` has a nonzero `GL_{r+1}(𝒪_v)`-fixed vector.

The carrier universe `uV` of `Q₀` is a parameter, as in the target statement.

## Mathematical source

Mœglin and Waldspurger (Introduction and Théorème) work in `L²` of `GL(N)` with a fixed unitary
central character `ξ`, with `I(V, s)` the induced representation of §I.1. Let `(M, V)` be a
cuspidal datum with `m` equal blocks `V_1 = ⋯ = V_m` of size `N_1`, and `s = ((m - 1)/2, …,
(1 - m)/2)`. Then `I(V, s)` has a unique irreducible quotient `J(V)` (§I.11). The Théorème
says that the discrete part of `L²_χ`, for the class `χ` of such a datum, is the sum of the
`J(V)`. It also says that the classes of other cuspidal data contribute nothing to the
discrete spectrum. Over a number field this part is irreducible. In §II.3, p. 647, the local
component at every place `v` of the global representation `J` is `J(π_v, (1 - m)/2,
(m - 1)/2)`. This is the image of the normalized local intertwining operator on the
representation induced from `π_v[(m-1)/2] ⊗ ⋯ ⊗ π_v[(1-m)/2]` (§I.11, p. 640), hence a
quotient of that local induced representation.

Getz–Hahn, Theorem 10.8.1 and (10.36), state the result on `L²([GL_n])`, with the split
centre `A_{GL_n}` divided out. A noncuspidal irreducible summand `P` is a Speh representation
`(σ, m)` with `m > 1` and `m d = n`, for a cuspidal `σ` of `A_{GL_d} \ GL_d(𝔸_F)`. A summand with
`m = 1` is cuspidal. The rank `d` of the source is `d + 1` here, and the condition on
`A_{GL_d}` is `IsTrivialOnSplitCentre`.

The proposition combines this with the structure of `Q`. The forms of `Q` are `K`-finite and
their classes lie in `P`. `Q` is irreducible and the `K`-finite vectors of `P` form an
irreducible module (Getz–Hahn, Theorem 6.6.2). So `j` identifies `Q` with the `K`-finite
vectors of `P ≅ J(V)`. By Flath's theorem, `Q` is the restricted tensor product of its local
components, and these are the components of `J(V)` described above. At every finite place
`v`, take `A_v` to be the smooth local component `J(σ_v, (1 - m)/2, (m - 1)/2)`. It is a
quotient, in particular a subquotient, of `i(σ_v |det|^{(m-1)/2}, …, σ_v |det|^{(1-m)/2})`.
Fixing a vector in the product of the other local components embeds `A_v` equivariantly into
the restriction of `Q` to `GL_{r+1}(F_v)`. At almost every place, `σ_v` is unramified, the
normalized operator is the identity on the spherical vector (§II.3), and `A_v` is spherical.

This is the cuspidal support of `Q` in the sense of Langlands, Proposition 2, and Getz–Hahn,
Theorem 10.7.1 with Langlands' Lemma 1 (GH pp. 286–287). Every automorphic representation is a
constituent of a representation induced from cuspidal data, and its local components are
subquotients of the local induced representations. The Library proves the existence of some
such data as `Langlands.Global.cuspidalSupportExistence`. The proposition asserts more: the
data of a noncuspidal discrete summand are the `m` twists of a single cuspidal `σ` by
`‖det‖^{(m-1)/2}, …, ‖det‖^{(1-m)/2}`.

The twist of `σ_v` by `|det_v|^t` is the local component of the twist of `σ` by `‖det‖^t`. In
the Library this is the local component of the twisted presentation
`Q₀.heckeDeterminantTwist (HeckeCharacter.normPower F t)`.

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup.
  22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`, SHA-256
  `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`, Introduction and Théorème,
  pp. 605–606 (PDF pp. 2–3); induced representations `I(π, s)`, §I.1, p. 607 (PDF p. 4);
  `J(π, a, b)`, §I.11, p. 640 (PDF p. 37); local components of the residual representations,
  §II.3, p. 647 (PDF p. 44).
- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*, Springer, 2024.
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`, Theorem 6.6.2,
  pp. 170–171 (PDF pp. 184–185); Theorem 10.7.1 and the remark on Langlands' Lemma 1,
  pp. 286–287 (PDF pp. 298–299); §10.8, Theorem 10.8.1 and (10.36), pp. 289–290
  (PDF pp. 301–302).
- R. P. Langlands, *On the notion of an automorphic representation. A supplement to the
  preceding paper*, in *Automorphic Forms, Representations and L-Functions*, Proc. Sympos. Pure
  Math. 33, part 1, 1979, pp. 203–207. `langlands-1979-notion-automorphic-representation`,
  SHA-256 `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`, Lemma 1, p. 203
  (PDF p. 198), and Proposition 2, p. 204 (PDF p. 199).
- D. Flath, *Decomposition of representations into tensor products*, in the same volume,
  pp. 179–183. `flath-1979-tensor-products`, SHA-256
  `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`, Theorem 4, p. 182
  (PDF p. 178 of the volume).
