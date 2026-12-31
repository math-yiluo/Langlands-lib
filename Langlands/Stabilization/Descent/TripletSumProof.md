# Counting representatives and comparing weights

`tripletSum` proves `TripletSumStatement` using the coefficient
identity `coefficientLeviDescent` from `Coefficient.LeviProof`. The argument follows
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.6.5, printed pp. 709–710.

For a transitive action in `IsTripletOrbit P K T I`, the point stabilizer
is the restriction to $P$ of $T\vee K$. Indeed $T$ normalizes $K$, so
$T\vee K=KT$ as sets. Orbit–stabilizer now gives the relative index.
The action for (1) uses normality of the endoscopic dual group in the
automorphism group. For (2), first use the normalizer of the Levi and
then the centrality of its fixed centre. Over each point of the first
orbit in (2) the second orbit has the same size. Decomposing the fibre as
a dependent sum gives the product of indices.

The common torus gives the central intersection via `tripletCentre`,
since the triplet stabilizer lies in the ambient automorphism group.
`tripletMultiplicity` gives nonzero multiplicities and the identity
$w n_1 e = w' n_2 d$, where $d$ and $e$ are the two barred automorphism
orders. In particular both indices forming $n_2$ are nonzero, so the
dependent sum used above is finite. The coefficient proposition gives
$a c^{-1} b^{-1}=d^{-1} e$ for the ambient coefficient $a$, Levi
coefficient $b$, and primed relative coefficient $c>0$. Its right hand
side is nonzero, hence $b\ne 0$. Clearing denominators gives $ad=bce$.
Combining the two identities and cancelling $d$ gives
$n_1 a/w'=n_2 bc/w$.

Finally each representative set is equivalent to the dependent sum of
its fibres over the finite class set. Both sets are finite. Summing a
function pulled back from the class set multiplies each value by the
corresponding fibre size. The rational equality just proved transfers to
complex scalars and gives the equality of the sums.
