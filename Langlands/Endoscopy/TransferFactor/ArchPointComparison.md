# Central equivalence and transport of endoscopic points at infinity

These comparisons in `Arch.Weil` are steps in the proof of the
[archimedean equivalence assertion](ArchEquivalence.md) of Langlands and
Shelstad, *On the definition of transfer factors* (1987), §4.4, p. 34.
They treat the case of §1.2(iii) in which the change of distinguished
semisimple element after conjugation is central in the ambient dual group.
The relative comparison uses §3.7.

## Three comparisons

Work over a characteristic-zero field isomorphic to $\mathbb R$ or
$\mathbb C$, with a separable closure, fixed Weil transfer data for the
first datum and a common absolute value. First use the matrix presentation
`TwistedMatrixLGroup` with a common `aL` and fixed endoscopic group $H$.
Suppose `D.IsEquivalence D' x`, so conjugation by $x$ takes one extension
to the other and $x s_D x^{-1}=z s_{D'}$ with $z$ central. On the second
side conjugate the pinned dual embedding and **both** Weil sections by $x$.

* `DeltaZeroEquivalenceStatement` asserts equality of the products
  $\Delta_0$ for any two admissible choices at the same $(h,g)$, with $g$
  strongly regular in the quasi-split group.
* `InnerFormRelativeFactorEquivalenceStatement` asserts equality of any two
  witnessed relative values at $(h,g;h',g')$, with $g,g'$ strongly regular
  in the inner form. The geometric identification is the same. The
  cochains realizing the twist can differ.
* `PointEquivalenceStatement` uses ordinary matrix data and allows another
  group $J$ on the second side. Given a compatible
  [point transport](WeilPointTransport.md) $\alpha:H\simeq J$, the two
  conclusions hold with $\alpha(h)$ and, in the relative comparison,
  $\alpha(h')$ as the second side's endoscopic arguments, using its pinned
  embedding. This includes the action of compatible self-equivalences.

## Pulling the dual data back

`EquivalenceTransport.pull` composes the dual torus map and both families
of root homomorphisms with inverse conjugation by $x$. It replaces $s_T$
by $t s_T$ for a character $t$ in the original coordinates of the second
choice. In `pull_choice` the torus centralizer property gives $t$ mapping
to $z$. A nontrivial root homomorphism cannot be fixed by dilation of its
parameter by a scalar other than one. Centrality thus makes $t$ trivial
on every coroot. The coroot span on the simply connected cover gives
$\operatorname{res}_{\mathrm{sc}}(t)=1$.

This restriction preserves the sign witnesses for $\Delta_I$ and
$\Delta_{III_1}$. Conjugating the splittings, Tits representatives and
$\chi$-embeddings back preserves the comparison cocycle for
$\Delta_{III_2}$. The proof uses archimedean torus duality for the sign
value comparisons and the coherence of the $\chi$-embedding construction
for the last value. The root products and the points stay fixed. This
proves equality of both the quasi-split part of the relative formula and
the full product for the pulled choice. `deltaZeroEquivalence` then uses
choice independence on the first side.

For `innerFormRelativeFactorEquivalence` the relative cocycle supplies
conjugators giving strong regularity of the two quasi-split images. Pull
both choices back, keeping the second cochain, quotient and lattice map.
In `IsSUElement` the two restriction equations are unchanged by the
central corrections. This gives equality of the entire predicates for
relative $\Delta_{III_1}$ values, hence equality of their chosen values.
The [inner-form independence theorem](ArchInnerIndependenceProof.md)
compares the resulting two evaluations for $D$.

## Changing the endoscopic group

`PointTransport.pull` composes the endoscopic torus inclusion into $J$
with $\alpha^{-1}$ and supplies the root pairing, base and root maps on
the resulting index set. `PointTransport.pull_choice` uses compatibility
on the pinned tori to pull admissibility and the dual torus equation back
from $\alpha(h)$ to $h$. Equality of root sets permits reindexing the
$\Delta_{III_2}$ data and preserves $\Delta_{II}$ and $\Delta_{IV}$.

`pointEquivalence` does this first for the single pair and then for both
pairs in the relative formula. In the latter case it uses
[`Weil.PointTransport.coordinates`](WeilPointCoordinates.md) in both
directions at both inclusions to preserve the relative value predicate.
The two fixed-group comparisons now apply.
