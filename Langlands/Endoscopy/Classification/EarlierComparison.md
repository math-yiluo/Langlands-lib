# The earlier global comparison on a Hecke fibre

This module states how the global comparison made before the late local
unitarity step produces one fibre `PacketTable.Transfers.Fibre` satisfying
both `Fibre.Earlier` and `Fibre.Discrete` (module
`Langlands.Endoscopy.Classification.LateComparison`). These are the two
properties that `LocalSystem.EarlierInput` (module
`Langlands.Endoscopy.Classification.LateStages`) asks of a fibre at each
parameter in the global range.

## Sources

- J. Arthur, *The Endoscopic Classification of Representations: Orthogonal
  and Symplectic Groups*, AMS Colloquium Publications 61, 2013,
  Proposition 7.2.1, Lemma 7.3.2, p. 405, and §7.4 (7.4.7)–(7.4.16),
  printed pp. 418–424.
- C. P. Mok, *Endoscopic classification of representations of quasi-split
  unitary groups*, arXiv:1206.0882v5, Proposition 8.3.1 and §8.4
  (8.4.1)–(8.4.10), pp. 238–241.
  This is the same argument for unitary groups.

The module records the global quantities of that argument as data, in
`PacketTable.Transfers.EarlierComparison`, and the identities between them as
hypotheses, in `EarlierComparison.Inputs`. It does not build these quantities
from the trace formula, and it does not prove the hypotheses. The statement
`EarlierComparisonStatement` says that the hypotheses yield both properties of
the fibre.

## Notation from the sources

Arthur Proposition 7.2.1 and Mok Proposition 8.3.1 supply special
globalizations of the non-generic square-integrable local parameter $\psi$.
Write $\dot F$ for the global field, $\dot G$ for the group and $\dot\psi$
for the global parameter in $\Psi_2(\dot G)$ localizing to $\psi$ at $u$.
The sources use product tests $\dot f = f \otimes t$, where $f$ is a test
at $u$ and $t$ is a test at the remaining places.

Write $m=|\Psi(\dot G,\dot\psi)|$ for Arthur's orbit count. On p. 418,
each individual representation $\dot\pi_G$ in the discrete spectrum has
nonnegative integer multiplicity $n_{\dot\psi}(\dot\pi_G)$. On the invariant
tests the trace is constant on its orbit $\dot\pi$. Arthur defines the
modified coefficient by
$$n_{\dot\psi}(\dot\pi)
  = m^{-1}\sum_{\dot\pi_G \mapsto \dot\pi} n_{\dot\psi}(\dot\pi_G).$$
Thus in the discrete trace the orbit has weight $m\,n_{\dot\psi}(\dot\pi)$.
Arthur cancels $m$ on both sides to obtain (7.4.8) on p. 419. The distinction
matters when $m=2$ in the even orthogonal case. In Mok (8.4.3), $m=1$.

## Local terms and coefficients

`PacketTable.Summands B x Label` stores local and scalar data.

- `Index` indexes the terms.
- `away s` is an auxiliary label in `Label`.
- `term s` is a `LocalGroup.DiscreteTerm`.
  This bundles the irreducible label, a representation of the full group of
  points with a positive invariant form, and an injective intertwining map from
  the model of the label. The ambient representation can be the model itself
  when it already has such a form.
- `weight s` is a nonnegative real weight. With the source measures the
  intended weights are the individual multiplicities, or their sums
  $m\,n_{\dot\psi}(\dot\pi)$ when grouping by orbit.
- `levelFinite` says that for each test $f$ at $u$, only finitely many
  summands $s$ have $\mathrm{weight}(s)\,\Theta_{\mathrm{term}(s)}(f) \ne 0$.

In the intended application one fixes a level away from $u$, takes tests
invariant at that level and retains the discrete summands with nonzero
invariant vectors there. A test at $u$ is bi-invariant under some compact
open subgroup at $u$. Finiteness of the summands of the Hecke fibre with
invariant vectors at the resulting global level would give `levelFinite`.
The structure assumes the per-test finiteness directly. It does not impose
a fixed level or automorphic occurrence.

`Summands.coefficient f` is the finitely supported function on `Label`
$$\ell \mapsto \sum_{s \,:\, \mathrm{away}(s) = \ell} \mathrm{weight}(s)\,\Theta_{\mathrm{term}(s)}(f).$$
With the intended identification of local terms and auxiliary traces this
is the coefficient of $\ell$ in the discrete trace on Arthur p. 418, hence
in $m$ times (7.4.8), or in Mok (8.4.7). `Summands.Selected l` consists of
the terms of nonzero weight with auxiliary label `l`.

## The comparison data

`EarlierComparison D x` records the following data. The interpretations of
the labels and functions below describe their intended use in the sources.

- The global data of `Fibre` consist of `E`, `c`,
  `involutive`, `classical`, `unitary`, `place`, `blocks` and `degree`. The
  distinguished place `place` is $u$.
- The global pair-factor data `roots` and `signs` of `Late.Slice`.
- `Label` is the type of components away from $u$, and `Aux` is the type of
  tests $t$ away from $u$. `trace ℓ t` is the character of $\ell$ at $t$.
- `chosen` assigns to each character $\xi$ of the component group the selected
  component away from $u$. In Arthur, pp. 421–422, this is $\dot\pi_{V,\xi}$ at
  the places $V$, the representations $\dot\pi_{V,U}(1)$ outside $U \cup V$,
  and the remaining components chosen at the other places of $U$. Mok,
  pp. 239–241, makes the same choice.
- `auxiliary y` gives the coefficients, on the components away from $u$, of
  the expansion of the stable linear form away from $u$ at the component $y$.
- `stable y f` is the factor at $u$ of the stable linear form at the component
  $y$. The variable $y$ is already shifted by the Arthur element
  $s_{\dot\psi}$, so $y = 0$ is the unsigned term.
- `spectral` holds the weighted local terms and their auxiliary labels.
- `discrete f t` is the $\dot\psi$-component $I_{\mathrm{disc},\dot\psi}$ of
  the discrete part of the trace formula, at $f \otimes t$.
- `proper f t` is the contribution of proper Levi subgroups to its spectral
  decomposition.
- `endoscopic y f t` is the value $\dot f'(\dot\psi')$ of the stable linear
  form of the endoscopic pair $(\dot G', \dot\psi')$ that corresponds to $y$.

`EarlierComparison.slice` is the `Late.Slice` with `main` the coefficients
`spectral.coefficient` and `distinguished` the stable factors `stable`. The
other fields are copied. `EarlierComparison.fibre` is the `Fibre` with this
slice. Its main coefficients are computed from the supplied weighted terms.
Neither the structure nor `Inputs` identifies the localization of `blocks`
at `place` with the given parameter, or requires the supplied functions to
come from the trace formula. In particular, changing `place` leaves the
identities unchanged. The application must separately realize the terms
as the correct discrete summands at $u$ and identify `trace` with the common
family of auxiliary traces on both sides.

## Hypotheses

The structure `EarlierComparison.Inputs` has the following fields.

- `spectral`: the spectral decomposition (Arthur (4.1.1), p. 418; Mok p. 239)
  on product tests,
  $$I_{\mathrm{disc},\dot\psi}(f \otimes t) = \sum_\ell \mathrm{coefficient}(f)(\ell)\,\mathrm{trace}(\ell, t) + \mathrm{proper}(f, t).$$
- The `stable` hypothesis models the endoscopic decomposition (Arthur
  (7.4.7)) combined with the stable multiplicity formula. Arthur applies
  Lemma 7.3.2 to the indicated non-generic family and global induction for
  the smaller-degree terms. Mok checks Hypothesis 6.1.1 using Proposition
  8.2.1 before applying (8.4.1). After the shift by the Arthur element,
  the resulting formula on Arthur p. 418 and in Mok (8.4.2) takes the form
  $$I_{\mathrm{disc},\dot\psi}(f \otimes t) = \mathrm{scalar} \sum_y \epsilon(y)\, \mathrm{endoscopic}(y, f, t).$$
  Here $\epsilon$ is `Late.Slice.epsilon` and the scalar is
  `Late.Slice.scalar`, equal to $m/|S_{\dot\psi}|$. This retains $m$ on the
  stable side, just as the spectral side retains the full orbit weight.
  The sum uses the instance
  `Fintype.ofFinite`, as in `Late.Slice.Compared`.
- `factor`: on a product test the stable linear form at $y$ is the product of
  its factor at $u$ and its expansion away from $u$ (Arthur (7.4.9)–(7.4.11),
  pp. 419–420; Mok (8.4.4)–(8.4.6)):
  $$\mathrm{endoscopic}(y, f, t) = \mathrm{stable}(y, f)\sum_\ell \mathrm{auxiliary}(y)(\ell)\,\mathrm{trace}(\ell, t).$$
- The `proper` hypothesis says the proper Levi contribution vanishes. Arthur
  p. 418 uses nonfactorization through proper Levi subgroups for
  $\dot\psi\in\Psi_2(\dot G)$ together with global induction on the smaller
  classical factor. See also Mok p. 239.
- `independent`: the characters `trace` are linearly independent.
- `prescribed`: `Late.Slice.Prescribed` for the slice. This is the
  coefficient of the selected component away from $u$ (Arthur pp. 421–422,
  between (7.4.12) and (7.4.13); Mok pp. 239–240).
- `matched`: `Fibre.Matched` for the fibre. The stable factor at $y = 0$ is a
  finite combination of values of the normalized transfer of the table at the
  Arthur element.
- For each character $\xi$, `selected` requires the terms of nonzero weight
  with label `chosen ξ` to form a finite set. The finite character expansions
  in Arthur (7.4.16), p. 424 and Mok (8.4.10), p. 241 motivate this extra
  assumption on the supplied indices.

## Statement

`EarlierComparisonStatement` says that for every `EarlierComparison` whose
`Inputs` hold, the fibre `fibre` satisfies `Fibre.Earlier` and
`Fibre.Discrete`. The universes are those of `Fibre`, together with `b` for
the representation spaces of the local constituents and `n` for the index of
the summands.

## Scope and conventions

- All kinds of `Key` are covered: symplectic, odd and even orthogonal, and
  unitary. For unitary groups the involution `c` is nontrivial, as in Mok.
  There is no restriction on the rank beyond the hypotheses.
- The tests at $u$ are `LocalGroup.IdentityTest`: tests supported on the
  specified open subgroup. The local constituents `term s` are
  representations of the full group of points. For even orthogonal groups,
  the automorphic representations in the sources are taken on the special
  orthogonal group with symmetric tests. Passing from them to representations
  of the full orthogonal group of points is outside this module: the data
  consist of representations of the full group.
- The finiteness `selected` and the identities in `Inputs` are hypotheses
  here.
