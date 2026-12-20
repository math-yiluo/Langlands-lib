# Choosing regular starting weights in fixed residue classes

The common starting parameter used in the proof of AGIKMS, Lemma E.3.1,
can be chosen independently of the two fields under the comparison
hypotheses below. This module constructs the starting weights for the
finite central tests of `ProductRealCentre`. It derives their regularity
and realizes the desired residues at the same time.

Let $e>0$ be the exponent of the plane coordinates of `CentreChart`.
For any bound $B$ put $d=e(B+1)$ and $q_i=d(i+1)$, numbering rows from
zero. Given residues $r_i$, `start` assigns

* $0$ to lines,
* $2(q_i+(r_i\bmod e))$ to orthogonal planes,
* $2q_i+1$ to symplectic planes.

Every plane weight lies in $[2q_i,2q_i+2e)$. Since $d\ge B+e$, the
first plane exceeds $2B$ and the gap between any two planes exceeds
$2B$. The parities are immediate. On an orthogonal plane the added
half-weight $q_i$ is a multiple of $e$. Thus `weight_start` gives exactly
$\prod_i a_i^{r_i}$ for the varying factor of the central character,
where $a_i$ are the orthogonal plane coordinates.

`problem` needs a discrete parameter at the distinguished place, the
local direct sum assertion and the marked standard-image comparison.
`Discrete.reweight` then gives a discrete starting parameter for the
weights constructed with $B=0$. The bound in the resulting `Problem`
remains arbitrary and applies after dilation. If the character comparison
`Reads` holds and the product of powers divided by the shift equals the
required auxiliary character, `common_start` applies `CentreChart.corrected`
to the finite tests in both fields. The result gives arbitrarily large
common admissible scales. It does not construct the two global parameters.
