# Reducing simultaneous transfer to cuspidal pieces

These conditional statements formalize the filtration argument of
Mœglin–Waldspurger (MW), *Stabilisation de la formule des traces tordue*,
vol. 1, I.4.11(i) and I.4.12 (1)–(3), pp. 95–97
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
They use the [fixed-measure diagram](../SimultaneousTransfer.md).
Verifying the hypotheses for a twisted space requires separate mathematics.

## Indices and filtrations

`Layers D` grades **proper** Levi spaces by a bounded natural number.
The intended degree is $a_{\widetilde M}-a_{\widetilde G}-1$.
`sourceBelow n` means that every constant term in degree at least $n$
vanishes. At zero this is precisely cuspidality. Each pair index in the
extended target has a `label`, either `none` for a top coordinate or
`some p` for the chosen conjugacy class representative of a proper Levi.
Proper occurrences in the restriction equations have proper labels.
`targetBelow n` requires zero in all proper coordinates of degree at least
$n$. `AtDegree n` indexes the representatives of degree $n$, and `Fiber p`
indexes all the pair coordinates with label `some p`.

* `SourceGrading` unpacks the source isomorphism in I.4.2, p. 76. In
  `sourceBelow (n+1)`, the degree $n$ representative constant terms lie
  in the specified Weyl-invariant cuspidal subspaces `cusp`. They vanish
  together only in `sourceBelow n`, and any family in those subspaces
  lifts to `sourceBelow (n+1)`.
* `TargetLeading` uses only the inclusion I.4.12 (2). In a simultaneous
  family below $n+1$, the degree $n$ entries belong to `stableCusp`.
  Pair automorphism invariance already follows from `simultaneous`.
* `ProperDetection` and `ProperLifting` are the kernel and surjectivity
  inputs on each individual proper representative's invariant cuspidal
  space. The target there consists of families of stable cuspidal classes
  fixed by the respective pair automorphisms, as on p. 97. Products in
  these definitions model the finite sums of the application.
* `Comparison T U` records the equations for a top map $T$ and an
  extended map $U$. The latter projects to $T$ and agrees in each proper
  coordinate with the individual transfer of the representative constant
  term. All entries are fixed, relevant restrictions equal the appropriate
  shared entry, and irrelevant auxiliary restrictions vanish. See I.3.1,
  pp. 56–57, I.3.4, pp. 62–63, and I.4.11 (1)–(4), pp. 95–96.

## Three reductions

`FilteredInjectivityStatement` assumes coverage, source grading, proper
cuspidal detection, comparison and detection by $T$ on the ambient
cuspidal space. It concludes injectivity of $T$. The intended argument
uses coverage to kill $U x$ when $T x=0$, then descends in degree by
proper detection until $x$ is cuspidal.

`FilteredCuspidalStatement` assumes comparison and the inclusion of the
fixed stable cuspidal target in the image of the cuspidal space. It gives
equality, since on a cuspidal input the proper coordinates vanish.

`FilteredImageStatement` assumes source grading, target leading terms,
proper cuspidal lifting, comparison and the same cuspidal inclusion. It
concludes that the range of $T$ equals the projection of the simultaneous
subspace. The reduction is to lift the highest remaining degree of a
simultaneous family first on each proper representative and then by the
source grading, subtract its image under $U$, and descend. At degree
bound zero the restriction equations give a cuspidal projection. No
surjectivity onto the simultaneous subspace occurs among the hypotheses.
