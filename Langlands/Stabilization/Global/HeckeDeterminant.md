# Simple data supporting one parameter

`HeckeDeterminantStatement` gives the character obstruction of Arthur, *The Endoscopic Classification of Representations*, pp. 148–149, (3.4.6)–(3.4.7), and a bound on the number of simple data left by that obstruction. A second implication covers the two embeddings in Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, p. 93.

## The determinant comparison

For Arthur the field of the standard representation is the base field. The classification input `HeckeParameter.HasDeterminant` identifies the character \(\eta_\psi\) of the parameter with the signed constant coefficient of its degree \(N\) Satake polynomial. The identity is required at almost all finite places on every uniformizer. This is the determinant since the polynomial is \(\det(XI-A)\).

The Endoscopy input `SimpleFamily.Determinants` assigns an idele class character of order dividing two to each simple datum. The character and a Boolean label for the type of the dual group distinguish the data. The character alone suffices in odd degree or for nontrivial character. `HeckeTransfer.HasDeterminant` requires that at almost every place the standard matrix on a semisimple lift of Frobenius in the embedded endoscopic subgroup have determinant equal to the unramified character value. Both local conditions use the standard coordinates of `HeckeParameter`, including the Frobenius power for a place above the base place.

Under these hypotheses a datum with \(\eta_G\ne\eta_\psi\) satisfies `Excluded`. The class \(c(\psi)\) lies outside the image of transfer. Hence the discrete fibre is empty and the weighted compression trace vanishes at every radius over this class. Every regrouped component there is zero, including the invariant and stable parameter forms. These last conclusions concern the class expansions, without a choice of matching test. The obstruction comes from equality of almost all unramified character values for any putative preimage. Rank-one Hecke character rigidity is enough to detect this equality globally.

The simple data with matching character form a finite set \(U\) of size at most two, and at most one if \(N\) is odd or \(\eta_\psi\) is nontrivial. For even \(N\) and trivial character this leaves open the choice between the split groups with symplectic and orthogonal dual groups. Membership in \(U\) makes no assertion of occurrence.

## The unitary case

If the simple data inject into the two signs, the full set of simple data already has size at most two. This uses the Endoscopy input distinguishing the two embeddings of the same unitary group. It requires no determinant identities. In both cases `CoversParameter` means that all isotypic fibres over \((t(\psi),c(\psi))\) outside \(U\) are empty. The bound concerns the group index, independently of any Hecke type used to bound individual character sums.
