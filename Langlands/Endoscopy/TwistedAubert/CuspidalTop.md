# From the symmetric cut to the terminal quotient

This is an internal reduction for `CuspidalReversalStatement`. Let $W$ be a word of
$k$ supercuspidals of total rank $n>0$ and $B$ its block shape. Suppose $B$ is
symmetric under reversal. Let $Z$ be a signed cut complex whose input is isomorphic
to the normalized induction $I(W)$. Write $J$ for the induction of the reverse
word, $m=k-1$ (natural subtraction), and $q$ for projection to degree $m$ modulo
the incoming boundaries.

`GLComplex.compare_reversed` takes a map of representations $j$ from $J$ to the
term indexed by the cuts of $B$. Assume that it intertwines an operator $T$ on $J$
with the unsigned action on this term, and that $q\iota j$ is surjective, where
`insertTerm` is the coordinate inclusion $\iota$ in degree $m$. The result gives an
actual isomorphism from the terminal quotient to $J$ carrying the signed quotient
action to

$$
(-1)^m(-1)^{\lfloor k/2\rfloor}T.
$$

For $k=2a$ this is the sign in `CuspidalReversalStatement`. The construction of
$j$ and the Whittaker normalization of the operators are separate hypotheses or
steps in applying the reduction.

## Why the map is invertible

`CuspidalWord.induced_finite` applies preservation of finite length under
normalized induction to the irreducible cuspidal tensor. The same tensor gives
`CuspidalWord.isInduced`, hence the support used by `GLComplex.resolves` and the
class calculation `GLComplex.Induced.last_class`. The class of the terminal
quotient therefore equals the class of the input.

For `CuspidalWord.reverse_class` the permutation reversing the blocks conjugates
the Levi subgroups and transports the external tensor by reindexing. The theorem
`associatedCuspidalInductionFactorsTheorem` identifies the Jordan–Hölder factors
with multiplicity. Passing to the Grothendieck group gives the class of $J$ as
well. The composition length homomorphism now shows that the source and target of
$q\iota j$ have equal finite length. Additivity forces the kernel to have length
zero. Thus this very map is an isomorphism, and its inverse supplies the
comparison.

## The action on lifts

The cuts of $B$ are stable by `RowOrbits.reverse_cuts`. A vector supported on this
coordinate stays there under the signed action, since reflection is injective.
At that coordinate the definition of `signedDegree` gives `onTerm` multiplied by
the orientation of the cuts. By `traceWeight_eq_orbit_sign`, multiplying this
orientation by $(-1)^m$ gives the parity sign of the number of cuts in the left
half, including a possible fixed cut. `RowOrbits.leftCuts_eq` identifies those
cuts with the first $\lfloor k/2\rfloor$ boundaries.

For each vector $x$ in degree $m$ choose $v$ with $q x=q\iota j v$. By
`TraceDiagram.op_quotient` the images of the two lifts under the signed operator
still agree after applying $q$. Computing on $\iota j v$ using the preceding
orientation formula and the intertwining hypothesis gives the asserted identity.
