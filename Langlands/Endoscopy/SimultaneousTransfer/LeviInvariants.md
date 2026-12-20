# Cuspidal transfer on proper Levis and Weyl invariants

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
I.4.12, p. 97, (1)–(3), pass from cuspidal transfer for each Levi to Weyl
invariants. This reduction separates that passage from the leading terms of
the [filtrations](Filtration.md) and from the construction of the actions.

Fix a representative $p$ of a proper Levi. A `LeviAction` gives a second
diagram $M$ with its transfer $T$ and identifies the source at $p$ with
that of $M$ in the chosen Haar coordinates. A subgroup $W$ of linear
automorphisms of the latter preserves its cuspidal subspace. The subspace
`cusp p` corresponds exactly to the fixed part of this subspace.

The top data $e$ of $M$ map onto the pair labels $i$ over $p$. An
identification `align` takes the stable coordinate at $e$ to the coordinate
at its label. In the reverse direction it sends stable cuspidal vectors
fixed by pair automorphisms to stable cuspidal vectors fixed by datum
automorphisms. Two compatibilities are required.

* At $e$, transfer agrees after identification with the transfer at its
  label, up to a specified element of $W$ on the source.
* For $g\in W$, the aligned coordinate at $e$ of $T(gx)$ is obtained from
  a coordinate of $T(x)$ over the same label by a pair automorphism.
  `transport` identifies the spaces along equality of labels.

For fixed source vectors the first condition removes the Weyl translate.
Thus if all pair transfers vanish, all coordinates of $T$ vanish. The lemma
`detect` uses injectivity on cuspidal vectors to conclude. For lifting,
`expand` repeats a vector at each label in all its coordinates using the
inverse identifications. `expand_mem` places the result in the cuspidal
target of $M$. Given a cuspidal preimage $x$, the second compatibility and
pair invariance imply $T(gx)=T(x)$ by `fixes`. Cuspidal kernel detection
applied to $gx-x$ makes $x$ fixed. The first compatibility and coverage of
the labels then recover every desired pair coordinate, proving `lift`.

`LeviData` adds matching rows, the transfer equations and determination,
elliptic inversion and local comparison for $M$. `ProperPiecesStatement`
asserts that if such data exist for every representative then
`ProperDetection` and `ProperLifting` hold. The analytic inputs are those
of [elliptic detection and gluing](Elliptic.md) for the individual Levis.
The statement does not construct the actions, the local solutions or the
source grading.
