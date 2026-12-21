# Two Lie inputs on a single comparison field

Fix a finite field \(\kappa\) and an absolute rank bound \(N\).
`StandardLaurentInput` and `PairedLaurentInput` collect the two integral
Lie algebra identities over \(\kappa((t))\) needed in compact descent.
The inputs are indexed independently of any group argument or any
choice of descent charts.

* The standard input quantifies over `RootInduction`, its induced diagram
  and the local data in [`StandardLocalIdentity`](StandardLocal.md), with
  ambient character rank at most \(N\). The equation there is conditional
  on the Weyl and splitting group order tests, chamber and invariant frame,
  and normalizations for the original and induced data.
* The paired input quantifies over both root data of rank at most \(N\),
  the isogeny, the common action, a Levi pair and the two stable families
  as in [`PairedLocalIdentity`](PairedLocal.md). This retains the good
  prime condition, invariant frame, unramified families and compatible
  parameters and measures in `PairedAt`.

These are the local identities of Halleck-Dubé, *The weighted fundamental
lemma for non-split groups*, Theorems 16.6 and 17.9, pp. 152 and 174.
In each quantifier `CharP (LaurentSeries κ) p` forces \(p\) to be the
characteristic of the chosen field. The inputs only ask for integral
regular parameters.

## Specialization

Take \(\kappa\) to be the residue field of the local group problem.
In `CompactLieData.LocalModels.standard_of_laurent`, each barred face of
nonzero determinant has ambient rank bounded by that of the barred
datum by `placed_rank`. In `paired_of_laurent`, `pair_ranks` bounds
both members at every common index by the rank of the original datum.
This uses injectivity on the first coroot lattice, surjectivity of the
placement and the rational isomorphism between the two lattices. Applying
the inputs gives `StandardSource` and `PairedSource` of
[`CompactLocal`](CompactLocal.md).

The two `Unramified.RegularGeometry` lemmas apply these arguments on the
main transfer and at every node of stable subtraction. The excluded and
ramified cases require no Lie equations. This is the use of the Lie
inputs in the two expansions in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §§6.1–3, pp. 158–173.

## Prime range

`good_of_eventualBound` gives a sufficient numerical test using
[`GoodPrimeProof`](GoodPrimeProof.md). Put \(m=N!\,4^N\). A prime
\(p>N+1+m+12N^2m\) is greater than two and satisfies `WaldspurgerGood N p`,
by positivity of \(m\) and `rootPrimeTests_of_lt`. This estimate is
independent of the number of induced data. The splitting group order
and lattice conditions are separate fields of the local models. The
exponential bound on the original group is also separate.
