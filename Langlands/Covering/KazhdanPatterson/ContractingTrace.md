# Local character descent for noncentral positive elements

`Langlands.Jacquet.ContractingTrace.character` extends the compressed trace
argument of `Jacquet.LocalCharacterComparison` to a Levi element that can move
the compact part of the Levi. Write \(N,M,O\) for the upper, middle and lower
subgroups. Assume that \(M\) is closed and normalizes both radicals, that
factorizations in the order \(O M N\) are unique (`UniqueFactors`), and that
\(t\) is central in \(M\) with a basis of opposite Iwahori contractions.
Choose a compact open \(K\) with the forward and opposite contractions.
`Positive K N O y` means
\[
y(K\cap N)y^{-1}\subset K,\qquad y^{-1}(K\cap O)y\subset K.
\]
For \(b\in M\) with \(y=t^{-1}b\) positive, a local character value at \(b\)
descends unchanged to the ordinary Jacquet action. Both representations must
be admissible. The ambient group has the nonarchimedean, locally compact,
Hausdorff and totally disconnected hypotheses of the character theory.

## Compressed traces

Denote the translation by \(g\) followed by averaging over \(K\) on fixed
vectors by \(C(g)\). In `left_mul`, factor the inverse of an averaging
variable to write the variable in the order \(N M O\). The lower term fixes
the vector translated by \(y\), while conjugation by \(t\) moves the upper
and middle terms into \(K\). This gives \(C(t)C(y)=C(ty)\). The other
multiplication order follows from `compressedAction_mul_of_factor`, so
\(C(t)\) and \(C(y)\) commute.

In `descend` the lower term again fixes the translated vector, now for
translation by \(b\), and the upper term disappears in the coinvariants.
Averaging over \(K\cap M\) absorbs the middle term. Thus the fixed-vector
quotient map intertwines the two compressions at \(b\), even without
preservation of \(K\cap M\) by \(b\). Applying
`trace_compressedAction_mul_of_iwahoriContraction` gives `trace_eq`.

## Smaller subgroups and distributions

Given a sufficiently small basis subgroup \(L\subset K\), `shrink` forms
\[
J=L\cap t^a K t^{-a}\cap t^{-d} K t^d.
\]
Choose the powers so that the contracted upper and lower pieces of \(K\),
respectively, lie in \(L\). Uniqueness of factors gives a factorization for
the intersection. The contraction basis supplies exhaustion, and contraction
passes to the smaller pieces. Since elements of \(M\) commute with \(t\),
positivity at \(K\) implies positivity at \(J\) for every such element.

Choose a subgroup \(A\subset K\) with \(bA\) in the ambient neighborhood
of the character value \(c\). For each Levi test function supported in
\(b(A\cap M)\), choose \(J\subset A\) so small that the function is right
invariant by \(J\cap M\). For every point \(x\) of its support,
\(t^{-1}x\) remains positive at \(K\) and hence at \(J\). The translated
normalized indicator of \(xJ\) has mass one and lies in the ambient
neighborhood. Its distribution value is the compressed trace at \(x\)
(`coset_trace`), hence the Levi compression also has trace \(c\).
`from_cosets` writes the test function as its right convolution with the
normalized indicator of \(J\cap M\). Applying the distribution through the
dual integrated action gives \(c\) times the integral of the test function
for the chosen Levi Haar measure.
