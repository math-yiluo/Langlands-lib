# The canonical separated open: proof

`Langlands.AlgebraicGeometry.stableSeparatedOpen_spec.{u}` proves exactly
`Langlands.AlgebraicGeometry.StableSeparatedOpenStatement.{u}` from the module
`Langlands.AlgebraicGeometry.StableSeparatedOpen`. For a morphism of schemes
$f : X \to S$ write $P = X \times_S X$, $D \subseteq P$ for the image of the
diagonal $\Delta_f$, $p_1, p_2$ for the two projections and
$E = \overline D \setminus D$. The open `stableSeparatedOpen f` is
$U_f = X \setminus \overline{p_1(E)}$. The theorem gives its three
properties:

- `isSeparated_stableSeparatedOpen`: $U_f \to S$ is separated;
- `dense_stableSeparatedOpen`: $U_f$ is dense when $X$ is quasi-compact
  (`CompactSpace X`);
- `stableSeparatedOpen_eq_preimage`: for every cartesian square
  `IsPullback p h f g` with `g : T ⟶ S` universally open,
  `stableSeparatedOpen h = p ⁻¹ᵁ stableSeparatedOpen f`.

The argument is the elementary one sketched on the page of the statement; it
uses only the topology of scheme fibre products and the diagonal, and no
axioms other than `propext`, `Classical.choice` and `Quot.sound`.

## Restriction to an open subscheme

For an open $V \subseteq X$ the module defines `restrictProdMap f V`, the
morphism $V \times_S V \to X \times_S X$ given by `pullback.map` with the
inclusion `V.ι` on both factors and the identity of $S$. It is an open
immersion by Mathlib's `Scheme.pullback_map_isOpenImmersion`, hence an open
embedding of underlying spaces. The lemmas about it are:

- `diagonal_restrictProdMap`: $\Delta_{V/S}$ followed by it equals
  `V.ι` followed by $\Delta_f$ (checked on both projections);
- `fst_restrictProdMap`, `snd_restrictProdMap`: on points, the projections
  of the image are the images under `V.ι` of the projections;
- `preimage_range_diagonal_restrictProdMap`: the inverse image of $D$ is the
  image of $\Delta_{V/S}$. If a point $w$ maps to $\Delta_f(x)$, then
  $x = p_1(\Delta_f(x))$ is the image of $u = p_1(w) \in V$, so $w$ and
  $\Delta_{V/S}(u)$ have the same image, and injectivity of the open
  embedding gives $w = \Delta_{V/S}(u)$;
- `preimage_closure_range_diagonal_restrictProdMap`: the inverse image of
  $\overline D$ is the closure of the image of $\Delta_{V/S}$, because
  inverse image along a continuous open map commutes with closure
  (`IsOpenMap.preimage_closure_eq_closure_preimage`);
- `range_restrictProdMap`: its range is $p_1^{-1}(V) \cap p_2^{-1}(V)$, by
  Mathlib's `Scheme.Pullback.range_map` (the map on the base is the identity,
  a monomorphism).

## Separatedness

A scheme diagonal is an immersion (Mathlib's instance for
`pullback.diagonal`), so by `IsClosedImmersion.of_isPreimmersion` it suffices
that the image of $\Delta_{U_f/S}$ in $U_f \times_S U_f$ is closed. Take $w$ in
its closure. By the preceding lemmas its image $z$ in $P$ lies in
$\overline D$, and $p_1(z)$ is the image of $p_1(w) \in U_f$. If $z \notin D$,
then $z \in E$ and $p_1(z) \in p_1(E) \subseteq \overline{p_1(E)}$, which is
disjoint from $U_f$. Hence $z \in D$, and $w$ lies in the image of
$\Delta_{U_f/S}$ by `preimage_range_diagonal_restrictProdMap`.

## Density

`fst_mem_frontier_of_mem_boundary` takes an affine open $V$ of $X$ and a point
$e \in E$ with $p_2(e) \in V$, and shows $p_1(e) \in \overline V \setminus V$,
the frontier of $V$.

- $p_1(e) \in \overline V$: for an open $O \ni p_1(e)$ the open
  $p_1^{-1}(O) \cap p_2^{-1}(V)$ contains $e \in \overline D$, so it contains
  some $\Delta_f(x)$; then $x \in O \cap V$.
- $p_1(e) \notin V$: otherwise $e$ lies in the range of `restrictProdMap f V`,
  say $e$ is the image of $w$, and $w$ lies in the closure of the image of
  $\Delta_{V/S}$. Since $V$ is affine, $V$ is a separated scheme and every
  morphism from it is separated (Mathlib's instances), so that image is closed
  and $w$ lies in it. Then $e \in D$, contradicting $e \in E$.

For `dense_stableSeparatedOpen`, the affine opens cover $X$
(`iSup_affineOpens_eq_top`); compactness of $X$ gives a finite subfamily $t$
covering $X$. The finite union $N$ of the frontiers of the members of $t$ is
closed, and nowhere dense: the frontier of an open set equals the frontier of
its closed complement, which has empty interior (`interior_frontier`), and a
finite union of nowhere dense sets is nowhere dense
(`IsNowhereDense.biUnion`). Every point of $p_1(E)$ lies in $N$, by the lemma
above applied to a member of $t$ containing $p_2$ of the point, so
$\overline{p_1(E)} \subseteq N$ is a closed nowhere dense set and its
complement $U_f$ is dense (`isClosed_isNowhereDense_iff_compl`).

## Universally open base change

Fix a cartesian square `IsPullback p h f g`, with $p : Y \to X$, $h : Y \to T$,
and let $\psi : Y \times_T Y \to X \times_S X$ be `pullback.map h h f f p p g`.

- `isPullback_fst_pullbackMap`: the square with $\psi$ on top, the first
  projections on the sides and $p$ at the bottom is cartesian. Pasting the
  kernel-pair square of $h$ with the given square gives a cartesian square
  with top $p \circ p_2$, left side $p_1$, right side $f$ and bottom
  $g \circ h = f \circ p$. Since $p_2 \circ \psi = p \circ p_2$, it is also the
  composite of the square in question with the pullback square of
  $X \times_S X$ (top $p_2$, sides $p_1$ and $f$, bottom $f$), so
  `IsPullback.of_right` gives the claim.
- `isPullback_diagonal_pullbackMap`: the square
  $\Delta_h, p, \psi, \Delta_f$ is cartesian. Followed by the previous square
  it composes to the trivially cartesian square with identities on top and
  bottom and $p$ on both sides (`IsPullback.of_id_fst`, using
  $p_1 \circ \Delta = \mathrm{id}$), and `IsPullback.of_right` applies again.

The map $p$ is universally open as a base change of $g$, and then $\psi$ is
universally open as a base change of $p$ by the first square
(`MorphismProperty.of_isPullback`); both are therefore open continuous maps.
Mathlib's `Scheme.exists_preimage_of_isPullback` gives, for a cartesian square
of schemes, a point of the corner over any two points with the same image.
With it the proof of `stableSeparatedOpen_eq_preimage` shows:

- $\psi^{-1}(D_f) = D_h$, using the diagonal square for $\subseteq$ and its
  commutativity for $\supseteq$;
- $\psi^{-1}(\overline{D_f}) = \overline{D_h}$, since $\psi$ is open and
  continuous; hence $\psi^{-1}(E_f) = E_h$;
- $p_1(E_h) = p^{-1}(p_1(E_f))$: one inclusion from commutativity of the
  first square, the other from lifting a pair $(e, y)$ with
  $p_1(e) = p(y)$ to $Y \times_T Y$ through that square;
- since $p$ is open and continuous,
  $\overline{p_1(E_h)} = p^{-1}(\overline{p_1(E_f)})$, and taking
  complements gives $U_h = p^{-1}(U_f)$.
