# Compact representatives of transferred values at each height

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 29–30 and 34–37, constructs the local supplementary function in
(3.2′) by studying its stable germs. This module gives a conditional
transfer argument for local representability. The input is an
independent ordinary orbital realization of a comparison defect.

For an auxiliary height map $H$, `HasHeightRepresentatives` requires one
compact stable orbital class $x_b$ for each height $b$. On every parameter
fibre at $b$, evaluation of $x_b$ must give the prescribed linear form on
all stable geometric arguments supported on that fibre. There is no
smoothness condition relating the $x_b$ at distinct heights.

Let $P$ be an `AuxiliaryProjection`, with norm $n$ and height projection
$p$. For an ordinary fixed-character almost compact orbital class $u$,
`AuxiliaryProjection.pullForm` evaluates $u$ on the ordinary argument
obtained by dual transfer from $\delta$. For a representative $g$ of $u$,
`pullForm_fibre` computes this value on the fibre of $c$ as

$$
\delta\bigl(\operatorname{transfer}(g_{p(H(c))})\bigr).
$$

Indeed, `transfer_fibre` puts the transferred distribution over $n(c)$.
The lemma `SourceHeight.slice` then makes all terms of the ordinary
height sum vanish except at the height of $n(c)$, which equals $p(H(c))$.
Transferring the component at $p(b)$ therefore works simultaneously for
all $c$ of height $b$ (`pullForm_representatives`). If the source fibre
of $n(c)$ is empty, `pullForm_empty` gives zero by `supported_empty`.
No source representative of $n(c)$ is required.

## Which comparison is needed

Write $T\delta$ for the dual transfer, $R$ for the proper ambient sum,
$U$ for the supplementary distribution and $I$ for the invariant
integral. In Arthur, *A stable trace formula I. General expansions*,
§6, pp. 83–85, (6.1)–(6.4), the full quasi-split endoscopic integral
on the transferred argument is $R(\delta)+U(\delta)=I(T\delta)$.
In particular, the full difference of III (3.1) vanishes on this
transfer, as used in III, §7, p. 111, proof of Corollary 7.4.

For a supplementary datum and matched individual data satisfying
`ArthurIndividualData.Equations`, `comparison_and_full` proves the
distinction explicitly. On the given nonprincipal transfer,
`C.E.integral C.stable` gives $R(\delta)$. Thus `weightedDefect C`
there is $R(\delta)-I(T\delta)=-U(\delta)$. This follows from
`LocalizedLevi.supplementary_eq`, `individualDifference_eq` and
the two individual equations. The full endoscopic integral `IE`
has zero difference from $I(T\delta)$.

`representatives_of_comparison` assumes a map $\rho$ realizing
`G.ordinaryValue P.source T C`, the projected `weightedDefect C`,
in the sense of `SourceCentre.Realizes`. Arthur III (3.1) alone
does not provide this realization in the quasi-split case.
`heightTransfer` preserves the comparison identity with the projected
compact inputs. Singular evaluation of $\rho$ identifies the resulting
supplementary form with `pullForm` applied to $-\rho(f)$. This gives
compact representatives for every auxiliary height. Constructing a
single uniformly smooth, centrally equivariant function requires a
further interpolation argument.
