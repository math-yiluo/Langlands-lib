# Extracting a quotient of the normalized Jacquet module

`starTableQuotient` proves [StarTableQuotientStatement](StarTableQuotient.md).
Write $J$ for the admissible normalized Jacquet module of $\pi$ along the
specified parabolic, and $e:M\simeq G\times H$ for the Levi isomorphism,
where $G=\mathrm{GL}_n(E)$ with $n>0$ and $H$ is the residual group. Write
$V_a$ for the chosen model of a residual class $a$. Suppose $\rho$ is
irreducible and supercuspidal and $(\rho\boxtimes V_a)\circ e$ has positive
Jordan–Hölder multiplicity in $J$. The proof constructs a surjective $M$-intertwiner
$$
J\twoheadrightarrow (\rho\boxtimes V_b)\circ e
$$
for some residual class $b$. The first factor stays fixed throughout.
The class $b$ may differ from $a$.

This is the single general linear factor step behind the passage from a
nonzero derivative to an embedding discussed after Definition C.2.1 in
[AGIKMS, Appendix C](https://arxiv.org/abs/2410.13504v3), p. 167. The proof
of Lemma C.2.2 on p. 168 uses a Jacquet quotient with repeated factors in
the highest derivative argument applied in Lemma C.3.1, pp. 170–171.
The theorem here stops at the Jacquet quotient, before Frobenius reciprocity.

## From a positive entry to a product quotient

The composition series witnessing `TableLevi.Multiplicity` gives finite
length of $J$. Pulling back along $e^{-1}$ gives the product representation
$W=J\circ e^{-1}$, preserving both finite length and admissibility.
`isSubquotient_of_positive_multiplicity` gives $(\rho\boxtimes V_a)\circ e$
as a subquotient of $J$.

`StarTableQuotient.project` restricts this subquotient along
$g\mapsto e^{-1}(g,1)$. On the tensor, $G$ now acts through $\rho$ alone.
A coordinate in a basis of $V_a$ gives a $G$-map to $\rho$, and the proof
chooses a coordinate nonzero on a nonzero pure tensor. This map is onto by
irreducibility. Transitivity of the subquotient relation gives $\rho$ as a
subquotient of $W|_G$.

[`starCuspidalSlice`](StarCuspidalSliceProof.md) gives a surjection
$W|_G\twoheadrightarrow\rho$ using supercuspidality and admissibility of
$W$ on the product. With finite length of $W$ and admissibility of $\rho$
from supercuspidality, [`starProductQuotient`](StarProductQuotientProof.md)
then gives an admissible irreducible $H$-representation $\tau$ and a
surjective product intertwiner $f:W\to\rho\boxtimes\tau$.

## Returning to the Levi

`StarTableQuotient.model` takes the irreducible isomorphism class of $\tau$.
Equality of classes gives an equivalence from the chosen representative to
$\tau$. Its inverse transports admissibility to that representative, giving
$b$ in `LocalGroup.Irr` and an equivalence $d:\tau\simeq V_b$.

`StarTableQuotient.transport` composes $f$ with $1_\rho\otimes d$.
On pure tensors this equivalence intertwines both actions. Evaluating the
product intertwining identity at $e(m)$ replaces the source action by
$J(e^{-1}(e(m)))=J(m)$ and gives the required pullback on the target.
The underlying linear map remains surjective.

`admissibleExternalTensor` gives irreducibility of $\rho\boxtimes V_b$,
which passes to $M$ along $e$. A nonzero pure tensor in the target has a
preimage, so the surjection is nonzero. Applying the outgoing map case of
`SimpleMapMultiplicityDetectionProof.positive_of_simple_map` to any
multiplicity recorded for this tensor gives strict positivity.
