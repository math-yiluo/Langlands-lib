# Proof of the construction of the compact map

`Langlands.Stabilization.Local.CompactSpectrum.compactPhiConstruction`
proves the full [`CompactPhiStatement`](CompactPhi.md). The source is
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.1.3(ii), proof on printed p. 941 (PDF p. 381): the Paley–Wiener theorem
([42] Th. 3.3, [81] Th. 6.1 in their bibliography), the finiteness of the
elliptic representations modulo imaginary twists that contribute for a test
bi-invariant under a given compact open subgroup, and the Paley–Wiener
property of $\mu\mapsto{}^cJ(\mathrm{Ind}(\tilde\pi_\mu),f)$. The level
assertion is the remark on printed p. 944 (PDF p. 384) in the proof of
VIII.1.4(6): the proof of 1.3 yields a compact open subgroup of $M(F)$ that
depends only on a compact open subgroup of $G(F)$ under which the test is
bi-invariant. The source is
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

The representation theory enters only through the hypotheses `Matches`,
`FiniteAtLevel` and `PaleyWiener` of the statement. The properties of a
single inducing family come from `compactCharacter`, the proof of
`CompactCharacterStatement` in the module
`Langlands.Stabilization.Local.CompactCharacterProof`: linearity in the test
(first assertion), the finite expansion `Polynomial` in the twist (second),
and vanishing of the compact value when the original character vanishes off
the polar divisor on the section at the origin (fourth), together with
`Relabels.equal` (fifth).

## Weyl identifications

`Matches.compatible` shows that a Weyl identification `S.weyl i j μ ν c`
gives
$$
{}^cJ_i(f,\mu)=c\,{}^cJ_j(f,\nu).
$$
By `Matches`, the family $i$ at $\mu$ is a relabelling of the family $j$
rescaled by $c$ at $\nu$, so `Relabels.equal` identifies the left side with
the compact value of the rescaled family. The rescaled family has inducing
distribution `D.J ∘ (c • id)`, so its compact value at $f$ is by definition
${}^cJ_j(c\,f,\nu)$, and linearity from `compactCharacter` turns this into
$c\,{}^cJ_j(f,\nu)$.

## One level for all tests of a given level

The private lemma `representatives` fixes a compact open subgroup $K$ of $G$.
`FiniteAtLevel` gives a finite set $F$ of indices such that for every
$K$-bi-invariant test $f$ and every $i\notin F$ the character $J_i(f)$
vanishes on the section at the origin off the polar divisor. The second part
of `PaleyWiener`, applied to $F$, gives a compact open subgroup $L$ of $M$.
For a $K$-bi-invariant $f$ the system $a_i={}^cJ_i(f,\cdot)$ satisfies the
three hypotheses of `PaleyWiener`: $a_i=0$ for $i\notin F$ by the vanishing
assertion of `compactCharacter`, each $a_i$ is a trigonometric polynomial by
its second assertion, and the Weyl relations hold by `Matches.compatible`.
Hence there is an $L$-bi-invariant $\varphi$ whose orbital class has trace
${}^cJ_i(f,\mu)$ at every $(i,\mu)$. The subgroup $L$ depends only on $K$.

## Uniqueness

`Represents.unique` uses the first part of `PaleyWiener`, separation of
orbital classes by the traces: two linear maps satisfying the trace identity
give classes with the same traces at every test, hence agree.
`compactPhi_spec` states that the map selected by `compactPhi` satisfies the
trace identity, by the specification of choice.

## Existence and the level assertion

In `compactPhiConstruction`, every test $f$ is bi-invariant under some
compact open subgroup $K$ of $G$: `Hecke.TestFunction.commonCompactOpenBiInvariance`,
applied to the one-element set $\{f\}$, gives an open subgroup $K$ with
compact underlying set under which $f$ is left and right invariant, and the
two invariances combine to `IsBiInvariant`. This step uses that $G$ is a
Hausdorff, locally compact, totally disconnected topological group. Then
`representatives` gives a class $q_f$ with the prescribed traces, and a
choice $T(f)=q_f$ is made for every test.

The map $T$ is complex linear. By separation it suffices to compare traces:
each trace is a linear form on the orbital quotient, $T$ satisfies the trace
identity, and the compact values are linear in the test by
`compactCharacter`, so $T(f+g)$ and $T(f)+T(g)$, and $T(cf)$ and $c\,T(f)$,
have the same traces. This gives a linear map with the trace identity, and
`Represents.unique` gives uniqueness, which is the first assertion.

For the second assertion, let $T$ be any map satisfying the trace identity
and $K$ a compact open subgroup of $G$. Take $L$ from `representatives`. For
a $K$-bi-invariant test $f$ the representative $\varphi$ is
$L$-bi-invariant, and its class has the same traces as $T(f)$, so it equals
$T(f)$ by separation; this is `O.UniformLevel T`. The third assertion is
`compactPhi_spec`.
