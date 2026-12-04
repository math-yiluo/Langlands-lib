# Long simple roots of a pinned split group

The module `Langlands.Covering.BrylinskiDeligne.PinnedLongSimpleRoots` proves two
combinatorial facts about the long simple roots of a split pinning \(p\) with
indecomposable based Cartan matrix, used for Matsumoto's kernel theorem. The second fact
needs at least two simple roots. A simple root
\(\alpha\) is *long* when \(|\langle\beta,\alpha^\vee\rangle|\le|\langle\alpha,\beta^\vee
\rangle|\) for every root \(\beta\), as in `PinnedHigherRankMatsumotoKernelStatement`.

## Finite Cartan matrices

`SplitPinning.base_cartanMatrix_isFiniteCartan` shows that `p.base.cartanMatrix` is a
finite-type Cartan matrix (`Matrix.IsFiniteCartan`). The root pairing of a split pinning
need not span its character lattice. The proof therefore passes to the rational relative
root system of the pinning (`IsRootDatumOf.relativeRootReflectionData.rootPairing`). This
is a root system, so Mathlib's `RootPairing.Base.cartanMatrix_isFiniteCartan` applies to
the rational base `IsRootDatumOf.rationalBase`. That base has the same Cartan matrix up
to the equivalence `rationalBaseSupportEquiv`
(`cartanMatrix_rationalBaseSupportEquiv`).

The Library's classification `finiteCartanClassification` then numbers the simple roots
by one of the nine families `CartanMatrix.A n`, …, `CartanMatrix.G₂` of Mathlib.

## Lengths

Let \(\ell\) be the root length of `RootPairing.posRootForm ℤ`. For all roots,
\(\langle\beta,\alpha^\vee\rangle\,\ell(\alpha)=\langle\alpha,\beta^\vee\rangle\,\ell(\beta)\).
A long simple root has maximal length among all roots. The proof follows the argument of
`PinnedSteinbergDefectComparison`. If \(\alpha\) is long and \(a\) is a root of maximal
length, some root of maximal length has nonzero pairing with \(\alpha\). This uses
indecomposability through `FiniteCartanMatrix.indecomposable_exists_crossing` and
stability of the root lengths under reflections. The long-root comparison against that
root then forces \(\ell(\alpha)=\ell(a)\).

## The two facts

In terms of a numbered Cartan matrix \(N\) and a positive length function \(\ell\) with
\(N_{ji}\ell(i)=N_{ij}\ell(j)\), the module proves, family by family:

- `FiniteCartanMatrix.maxLength_propagate`: a property passing from \(j\) to \(i\)
  whenever \(N_{ij}=-1\) passes from one node of maximal length to every other node of
  maximal length.
  - Types \(A\), \(D\), \(E\): every off-diagonal entry is \(0\) or \(-1\), so the
    property passes along every edge, and indecomposability gives the claim.
  - Type \(B_n\): \(\ell(n-2)=2\ell(n-1)\) (indices from \(0\)), so the maximal nodes are
    \(0,\dots,n-2\), consecutive ones being joined by entries \(-1\) in both directions.
  - Type \(C_n\): the length is constant on \(0,\dots,n-2\) and \(\ell(n-1)=2\ell(n-2)\),
    so \(n-1\) is the only maximal node.
  - Type \(F_4\): the maximal nodes are \(0\) and \(1\), joined by a single bond.
  - Type \(G_2\): node \(0\) is the only maximal node.
- `FiniteCartanMatrix.maxLength_unit`: assume there are at least two nodes (the lemma takes
  a second node \(x_1\ne x\)) and \(N\) is outside the family \(C_n\) (\(n\ge2\)). Then a
  node \(x\) of maximal length either has a neighbour \(y\) with \(N_{xy}=-1\), or has a
  neighbour with \(N_{yx}=-1\) and \(N_{xy}=-3\). The second case is \(G_2\). The family
  \(B_2\) is excluded because its matrix is that of \(C_2\) after exchanging the two
  indices. The rank hypothesis is needed: type \(A_1\), with matrix \((2)\), lies outside
  the family \(C_n\) and its only node has no neighbour.

Translated back to the pinning:

- `SplitPinning.long_simple_propagate`: a property of roots that passes from a simple root
  \(j\) to a simple root \(i\) whenever \(\langle i,j^\vee\rangle=\pm1\) passes from one long
  simple root to every long simple root.
- `SplitPinning.exists_unit_pairing_of_long_simple`: if the based Cartan matrix is
  indecomposable, has at least two simple roots (`2 ≤ p.base.support.card`), and is not a
  numbering of `CartanMatrix.C n` with \(n\ge2\), then every long simple root \(\alpha\) has
  a root \(\beta\) with \(\langle\alpha,\beta^\vee\rangle=\pm1\). In type \(G_2\), take
  \(\beta=s_j(\alpha)\) for the other simple root \(j\). Then
  \(\langle\alpha,\beta^\vee\rangle=2-\langle\alpha,j^\vee\rangle\langle j,\alpha^\vee\rangle
  =2-3=-1\). The rank hypothesis is needed: in split type \(A_1\) the pairings of the
  simple root with the two coroots are \(2\) and \(-2\).

These are the facts behind two remarks of Matsumoto, both in rank at least two. In
nonsymplectic type, every long root \(\alpha\) has a root \(\beta\) with \(\alpha\beta^*=1\)
(proof of Lemma 5.4 (d)). In the paragraph before Lemma 5.8, he notes two things. In
nonsymplectic type, the root cocycles at roots of the same length agree. In symplectic
type, the simple system has a single long simple root. The cocycles at two long roots
need not agree in symplectic type. This module asserts no equality of cocycles:
`long_simple_propagate` only carries a property along unit pairings between simple roots,
and in type \(C_n\) it is trivial because there is a single long simple root.

## Sources

- H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples déployés*,
  Ann. Sci. École Norm. Sup. (4) 2 (1969), registered as
  `matsumoto-1969-sous-groupes-arithmetiques` (SHA-256
  `4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`): proof of
  Lemma 5.4 (d) on printed p. 26, and the paragraph before Lemma 5.8 on printed p. 29.
- The Cartan matrices follow Mathlib's `CartanMatrix` (Bourbaki, *Lie Groups and Lie
  Algebras*, Chapters 4–6, Plates I–IX). The classification used is the Library's
  `Langlands.LinearAlgebra.finiteCartanClassification`.
