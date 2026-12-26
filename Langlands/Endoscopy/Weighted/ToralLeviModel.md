# A reductive integral Levi containing the common torus

For a local Levi $i\colon M\to G$ with ambient integral model $\mathcal B$,
`LocalLevi.ToralModel` consists of a reductive integral model $\mathcal M$
of $M$, a closed immersion $\mathcal M\to\mathcal B$ extending $i$, an
integral torus model $\mathcal T$ of the pinned Levi torus and a map
$\mathcal T\to\mathcal M$ extending its inclusion.

`LocalLevi.exists_toralModel` derives these data from `LocalLevi.Integral`.
Take the common integral torus $\mathcal T$ supplied by that hypothesis.
Extend the cocharacter of the first chamber to $\mathcal T$ using
`IntegralModel.torusModelCocharacter`, and compose with the ambient
inclusion. Its generic centralizer is $M$ by the characterization of the
zero roots of a chamber direction in `LocalTorusSigns` and `LocalChamberEquiv`.

The integral dynamic centralizer construction in
`GroupScheme.IntegralModel.DynamicCentralizer` therefore gives an integral
model with the prescribed generic inclusion. The ambient model is reductive
by its two fibers. The centralizer of the integral cocharacter is smooth
and closed, hence reductive by the split torus centralizer theorem.
Commutativity of $\mathcal T$ factors its ambient inclusion through this
integral centralizer. The generic compatibility square follows by composing
with the monomorphism $i$.

Finally `ToralModel.mem_lattice_iff` applies the closed immersion criterion
from `LocalFaceModel` to identify the Levi Lie lattice with the inverse
image of the ambient Lie lattice.
