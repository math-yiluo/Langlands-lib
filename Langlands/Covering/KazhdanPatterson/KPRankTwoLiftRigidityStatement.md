# Rigidity from agreement of linear lifts in rank two

`Langlands.KazhdanPatterson.KPRankTwoLiftRigidityStatement` is an internal
sufficient condition for uniqueness in `KPRankTwoGlobalCorrespondenceStatement`.
It is stated here without proof.

Take the twist-zero Kazhdan–Patterson cover of $\mathrm{GL}_2$ over a number
field $K$ containing the $n$-th roots of unity. Keep the compactness, Steinberg
kernel and torus, Hilbert symbol, splitting and topology assumptions of the
global correspondence. Fix an injective coefficient character $\varepsilon$
and a nonzero finite right invariant measure $\nu$ on the automorphic quotient.
Let $V$ and $V'$ be genuine discrete subspaces of the same $L^2(\nu)$ for
$\varepsilon$. Assume that outside a finite set of finite places one can
choose at each $v$

* a representation of the twisted local cover for each subspace, with the
  respective right translation isotypicity property,
* a linear lift of each of these representations to $\mathrm{GL}_2(K_v)$
  in the sense of `IsKPFinitePlaceLocalLift`, and
* an equivalence of the two linear lifts.

The conclusion is equality $V'=V$ as submodules. All four representations
may have different spaces. Their choices may vary with the place, and the
linear lifts need not come from a single global representation.

## Origin and scope

The model for this implication is Y. Z. Flicker, *Automorphic forms on covering
groups of GL(2)*, Invent. Math. 57 (1980), §5.3, Corollary (a), pp. 179–180.
The corollary gives strong multiplicity one and multiplicity one in the
cuspidal and residual spectrum for a fixed central character. The statement
here includes additional mathematical content. One needs to recover equivalence
of the genuine local components from the character lift relations and the
equivalence on the linear side. One must also account for the central
characters, since only the action of the finite kernel is prescribed here.
With these comparisons and identification of the discrete spectrum in hand,
strong multiplicity one would give global equivalence and multiplicity one
would give equality of the subspaces. This formulation separates those issues
from constructing a lift or choosing a model of a cuspidal linear realization.
