# Proof of descent from a pointed orbit

The theorem `pointedOrbitDescent` proves `PointedOrbitDescentStatement`
from `Langlands.Ngo.Local.PointedOrbitDescent`.

It extends `orbitEvaluation` to an \(L\)-algebra map
\(E:L\otimes_F C\to L^W\), \(l\otimes a\mapsto (l\,x(\rho(w)a))_w\). For each
pair of distinct indices \(i,j\), choose an element separating the
corresponding evaluations; one exists because the maps \(x\circ\rho(w)\)
are pairwise distinct. Subtracting its value at \(j\) and dividing by the
difference gives values \(1,0\) at \(i,j\). For fixed \(i\), take the product
over \(j\), using the constant one when \(j=i\). This gives the indicator of
\(i\), so sums of scalar multiples give every tuple and \(E\) is surjective.
Both sides have dimension \(|W|\) over \(L\) by the dimension hypothesis, so
\(E\) is bijective. Since \(a\mapsto 1\otimes a\) is injective and \(E\)
restricts to `orbitEvaluation` on these elements, `orbitEvaluation` is
injective.

The monodromy relation on \(x\) implies on pure tensors, then by additivity,
that conjugating the coefficient of a tensor by \(\theta(i)\) and evaluating
at \(\pi(i)w\) gives \(\theta(i)\) applied to the old evaluation at \(w\).
Thus the preimage under \(E\) of a compatible tuple is fixed by every
coefficient automorphism, since \(\theta\) is surjective. The lemma
`GaloisAlgebraDescent.mem_range_includeRight_iff` descends this tensor to
an element of \(C\), whose image under `orbitEvaluation` is the tuple; it is
the only preimage by injectivity. Conversely, every value of
`orbitEvaluation` satisfies the relation:
\(\theta(i)(x(\rho(w)a))=x(\rho(\pi(i))\rho(w)a)=x(\rho(\pi(i)w)a)\).

Algebra maps preserve integrality, which gives one direction of the
integrality criterion. Conversely choose one monic polynomial over \(R\)
annihilating each value \(x(\rho(w)a)\). Their product is monic. Applying
each evaluation to the product evaluated at \(a\) gives zero by the
corresponding factor. Injectivity of `orbitEvaluation` proves that the
product annihilates \(a\).
