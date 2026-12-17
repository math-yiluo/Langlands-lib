# The connected centralizer of a complex dual torus element

`Langlands.Ngo.dualCentralizerStatement` proves
[`DualCentralizerStatement`](Centralizer.md). For a section $\kappa$ of the
pinned maximal torus $\widehat T$ of $\widehat G$, let $j:C\to\widehat G$
be any closed representative of its centralizer on all test schemes.
Then $C$ is smooth and affine, $C^\circ$ is connected reductive, and the
complex dual of the selected datum is isomorphic to $C^\circ$. The composite
of this isomorphism and the inclusions into $\widehat G$ restricts on
$\widehat T$ to `dualTorusInclusion D`.

This identifies the group $\widehat H$ of Ngô, *Le lemme fondamental pour
les algèbres de Lie* (2010), §1.8, p. 17, first two paragraphs
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
Ngô takes the torus and Borel in $\widehat H$ from the ambient pinning.
`IsKappaBase` specifies the inherited positive systems. The conclusion only
prescribes the map on the torus, so the proof applies to any base of the
subsystem and leaves the choice of root vectors free.

## Smoothness and reductivity

The first step works over a field with a connected reductive group $G$,
a maximal torus $i:T\to G$ and a section $s$ of $T$. Write $x=i(s)$ and
$C=Z_G(x)$. The closed immersion into the affine group $G$ makes $C$ affine.
`DualCentralizer.torus_le` puts $T$ in $C$ by commutativity.

`exists_multiplicative` applies `fieldFixedSubgroupRepresentability` to
conjugation by $C$ to get a closed representative $H=Z_G(C)$. Every point of
$H$ centralizes $T$ after all further pullbacks. Thus `maximalTorusCentralizer`
puts $H$ in $T$. The factorization is a closed immersion, so $H$ is commutative
and of multiplicative type by `IsMultiplicativeType.of_isClosedSubgroup`.
By definition $C$ centralizes $H$, and $x$ is a section of $H$. Consequently
$Z_G(H)=C$ on every test scheme. This argument imposes no order condition on $x$.

`structure_of_centralizer` now applies `multiplicativeTypeCentralizerReductive`
to obtain smoothness of $C$ and connected reductivity of $C^\circ$.
For split $T$, the map $T\to C$ factors through $C^\circ$ by
`IdentityComponent.existsUnique_factor_of_isSplitTorus`. Denote the factor by
$t$ and the composite inclusion $C^\circ\to G$ by $p$, so $p\circ t=i$.

## Root spaces and the common torus

`value_eq_one` compares character evaluation at the affine point over the
base field with composition of sections. For a nonzero vector $X$ in the
ambient weight space of $\chi$, `weight_fixed_iff` identifies the condition
that its dual-number point belongs to $C$ with
$\operatorname{Ad}(x)X=X$. The weight equation gives
$\operatorname{Ad}(x)X=\chi(s)X$, so the condition is $\chi(s)=1$.

`SubgroupFunctor.IsRepresentedBy.lie_eq_range_identityComponent` identifies
$\operatorname{Lie}(C)$ inside the ambient Lie algebra with the image of
$d p$. This differential is injective and preserves and reflects weights.
In `root_support` a nonzero root vector of $C^\circ$ therefore maps to a
nonzero ambient root vector fixed by $x$. Conversely, every nonzero ambient
root vector of weight trivial at $s$ lifts through $d p$ to a nonzero vector
of the same weight. This gives

$$
  \Phi(C^\circ,T)=\{\chi\in\Phi(G,T)\mid \chi(s)=1\}.
$$

`iso_of_support` uses `IsMaximalTorus.of_comp` and `rootDatumExistence` to
obtain a root datum for $t$. Equality of root ranges gives a bijection of
indices with the proposed split model. For each matching root,
`IsRootDatumOf.coroot_eq_of_comp_of_finite_weylImage` identifies the integral
coroot in the subgroup with the ambient one, using `splitTorusWeylImageFinite`.
The model has these same coroots. `splitCommonTorusIsomorphism` then gives
an isomorphism carrying the model's torus inclusion to $t$.

## Specialization to the dual datum

`section_trivial` applies `gmPoints_charOf` to `dualTorusSections D κ`.
The value of the character for $y\in D.Y$ is trivial precisely when
$\kappa(y)=1$. The roots of the ambient dual datum are the original coroots,
so `selected_range` gets exactly the indices `KappaRoot D κ`. The two
Chevalley realizations use the same lattice pairing and torus. Both root
and coroot of a selected index agree by construction with those at the
underlying ambient index. Applying the preceding comparison and composing
with $p$ gives the prescribed equality on the common torus.
