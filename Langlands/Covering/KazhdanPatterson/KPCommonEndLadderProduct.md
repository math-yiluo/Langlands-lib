# Irreducible products of the terminal class of a common-end ladder

For a cuspidal segment \(\Delta\), let \(d\) be the rank of its
cuspidal members and \(x\) the weak class at coordinate \(b\).
`HasKPCommonEndLadderTerminalProducts` asserts that for every such
\(\Delta\) and \(b\) and every \(k\geq 2\), there exists an
irreducible normalized induced product in rank \(kd\) of \(k\)
irreducible factors in class \(x\). The ladder consists of the
segments \([b-i,b]\) for \(0\leq i<k\).

`hasKPCommonEndLadderTerminalProducts_hilbertFamily` proves this
property for the parameter-\(c\) Hilbert-pairing Steinberg family,
assuming irreducibility of products of socles of weakly unlinked pairs.
The ladder has a compatible central character and a realized socle
product at that character. Its rows are pairwise weakly unlinked
and have distinct initial classes, so the distinct-initial-class
criterion makes the ladder product irreducible.

The embedding from `exists_injective_kpLeviInduction_of_isSocleProduct`
supplies the weak support of the ladder product. Its multiset comes
from the cuspidal word, and `commonEndLadder_hasScalarCut` selects
the \(k\) copies of the final class by least scalar modulus. The
terminal split of each row and the metaplectic tensor Jacquet length
formula give the fine Jacquet tensor on those splits via
`exists_genuineTensor_terminalRefinementJacquet`. Since the row
\([b-1,b]\) has a positive-rank prefix, the terminal collection has
two positive blocks. Applying
`exists_irreducibleInducedProduct_terminalBlock` yields the required
irreducible induction on the block of the \(k\) final members.
