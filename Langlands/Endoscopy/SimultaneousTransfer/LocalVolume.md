# Comparing two local measure normalizations

The local measure convention in [MatchingRows](MatchingRows.md) reflects
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.2.4 pp. 34–35 (`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF
SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The following general argument isolates its use for comparing two charts.

`LocalVolume f m n` means that $m(K)=n(f(K))$ for every compact $K$ in
some open neighborhood of the identity. `of_restrict` proves this for a
continuous homomorphism into a Hausdorff group with its Borel measurable
space, given a neighborhood $U$ on which $f$ is injective and carries the
restricted measure to the restriction to $f(U)$. Indeed $f(K)$ is measurable
and $f^{-1}(f(K))\cap U=K$.

Suppose $f:A\to B$ and $g:D\to C$ each satisfy `LocalVolume`. Let
$e:D\simeq A$ and $j:B\simeq C$ be topological group isomorphisms with
$j f e=g$. Assume $A$ locally compact, $C$ Hausdorff with its Borel measurable
space, $g$ continuous and $j$ measure preserving. `compare` proves
[ChartIso.Volume](TransitionAlignment.md) for $e$.

Choose a compact neighborhood $K$ in $A$ small enough for the two local
equalities to hold on $K$ and $e^{-1}(K)$ respectively. Since
$j^{-1}(g(e^{-1}(K)))=f(K)$, preservation of measure under $j$ equates
the volumes of the two images. Thus $K$ and its preimage have equal volumes.
This argument uses no global injectivity or surjectivity of $f$ or $g$.
