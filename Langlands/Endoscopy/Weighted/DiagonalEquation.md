# Descent from one interpolating tuple per jet

Fix an endoscopic induction and a diagonal model. A tuple of sections
`Represents` a local parameter if evaluation at the twisted branch is the
invariant point of that parameter in the endoscopic Levi chart. A prescribed
jet is `Liftable` if it admits sections in every sufficiently large degree and
each admissible tuple, in any degree, represents an integral parameter.
`SectionEquation` asks for one tuple of some degree and one such represented
integral parameter satisfying the weighted local equation. In particular,
`sectionEquation_of_eventually` applies if the equation holds for all
admissible tuples and represented integral parameters in all large degrees.

## Reduction to equations on large unramified stages

`LocalData.standard_of_sections` is conditional. Under the two prime
hypotheses, chamber and invariant frame, suppose that for each exponent
$r>1$ prime to $p$ and divisible by the order of the quotient group, and for
each jet depth $N$, the following holds above some residue size. At each
unramified stage with a split regular Cartan at infinity, for any unramified
quotient onto the group, normalized local diagram, diagonal model of
exponent $r$ and liftable prescription at depth $N$, one has `SectionEquation`.
Then `StandardLocalIdentity` holds over the original field. This reduction
does not prove the hypothesis about weighted equations on the sections.

The proof applies `standard_of_nearby_stages`. Given a lower integral
parameter, representative $X$ and sufficient diagram depth $n$, take
$r=(p+1)|\Gamma|$ and $N=\operatorname{leviJetOrder}(S,n)$. Increase the
residue bound to at least $r|D.I|$ and take the additional degree modulus
to be one. At a stage satisfying the quotient and diagram congruences,
`scalarDiagram_nonempty` gives the normalized upper diagram. Construct the
diagonal model and a jet for the scalar extension of $X$. This jet is
liftable by interpolation in every large degree and the tame lifting theorem
for **every** admissible tuple. The hypothesis supplies a tuple solving the
equation. Its local point is rational and has the prescribed generator
bounds, so `nearbySolution_of_tameJet` gives precisely the nearby solution
needed for descent. The bound may depend on the chosen depth and places no
size condition on the original residue field.
