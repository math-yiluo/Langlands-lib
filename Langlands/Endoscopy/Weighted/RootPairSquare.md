# The square of the exceptional root value

Let $K$ be a separable closure of the nonarchimedean local field $F$.
For a toral point $Z$ over $K$, an index $i$ and an integer $n$,
`ToralPoint.RootSquare F Z i n` consists of $x\in F$ with
$$
 x=Z(\alpha_i)^2\quad\text{in }K,\qquad \operatorname{ord}_F x=n.
$$
`RootSquare.isSquare_iff` says that $x$ is a square in $F$ exactly when
all Galois elements fix $Z(\alpha_i)$. Indeed any square root of $x$ in
$F$ maps to one of the two signs of the root value, and a fixed root
value descends. For a pair of order $1/2$, `RootSquare.not_isSquare`
uses `OnePair.moved` to rule out this fixedness.

Suppose that $M$ is a reflection-closed root set and
`ToralPoint.OnePair F Z M i d` holds. For a Galois correction of a datum
automorphism carrying $i$ into $M$, `GaloisCorrection.index_mem` sees
the Weyl factor as an element of the Weyl group of the subsystem. Thus
the corrected index also lies in $M$. Its root value has the same positive
order by invariance of the valuation. `index_pair` and `root_pair` give
the two possible indices and the two possible signs of the root.
`ToralChart.root_pair` applies this to the action on a character lattice
when the given datum action stabilizes $M$.

Now take an unramified quotient with an action stabilizing $M$, and
suppose $Z$ represents a regular parameter for $M$. Each Galois element
admits a correction, so $Z(\alpha_i)^2$ is fixed. Its extended order is
$d+d$. If $d+d=n$, `RegularParameter.rootSquare` gives an inhabitant of
`RootSquare` by Galois descent and the normalization of the extended order.
`RootInduction.localRootSquare` applies the result to the projected
parameter of a local induction. Only the original Levi root set needs to
contain the pair in this application.

This adapts the descent in `TransverseRationality` to the two base cases
of `SimpleRootPair`. In Halleck-Dubé, Lemma 16.20, (16.4.1), the resulting
order $n$ is one, and in Lemma 16.21, (16.4.3), it is two (pp. 158–160).
