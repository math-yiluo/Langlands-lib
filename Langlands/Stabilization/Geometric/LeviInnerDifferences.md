# Inner differences under the Levi constant term

The invariant distributions and induction pairing in Arthur, *A stable
trace formula. I. General expansions*, §1, pp. 13–18 and 22–23, especially
(1.7), motivate a statement on the test functions themselves.
`LeviInnerDifferencesStatement` uses `ParabolicDistributionStatement`,
`LeviConstantSupportStatement`, `HeckeCompactTypeStatement`,
`LeviConstantInvariantStatement`, `LeviSliceRegularStatement` and
`RegularConjugationStatement` as hypotheses.

Fix Levi integration data $D$, a source index $i$, the radical cells
hypothesis $h$, and a choice $H$ of archimedean compact on the target.
Write $j$ and $l$ for the associated local source and target indices.
Suppose the target test space is contained in the Hecke space for $H$,
and each member of the compact averaging group on this component agrees
at all infinite places with a member of $H_l$.

Let $f,f'$ be tests with $f'_l(x)=f_l(g^{-1}xg)$ for some $g$ in the
target height group at $l$ and every $x$ there. Write $C_i$ for the
normalized constant term integral `D.value i h`. Then
$$
 C_i f'-C_i f \in N_j,
$$
where $N_j$ is `innerDifferences` for the source at $j$. Thus the
difference is a finite linear combination of $a(y^{-1}xy)-a(x)$ with
$y$ in the source height group and $a$ smooth, compactly supported modulo
the central torus and satisfying the source central law. These functions
$a$ may range over the whole smooth component space.

Let $s$ be any set of global source indices and $C$ a linear map of
tests satisfying `D.RepresentsOn h s C`. It realizes the integrals at
indices in $s$ and vanishes on local components with no lift in $s$.
Then $(C f')_j-(C f)_j\in N_j$, also when $i$ is outside $s$. For every
linear form $d$ on the source tests satisfying `RespectsInner` at $j$,
this implies $d(C f')=d(C f)$.
