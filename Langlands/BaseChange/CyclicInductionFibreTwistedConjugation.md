# Change of basis in a twisted local trace

Let \(\pi\) be an admissible representation of \(\mathrm{GL}_n(F)\) with a
nonzero intertwiner \(A\) from \((\kappa\circ\det)\otimes\pi\) to \(\pi\).
Write \(e(g)=xgx^{-1}\) for conjugation by a change-of-basis matrix.
`CyclicInductionFibreTwistedConjugationStatement` gives an intertwiner \(B\)
for the same twist of \(\pi\). For any Haar measure \(\mu\) and Schwartz–Bruhat
function \(f\), the twisted distribution with \(B\) at \(f\) for \(e_*\mu\)
equals the twisted distribution with \(A\) at \(f\circ e\) for \(\mu\).

The proof uses \(\pi(x)\) to identify \(\pi\) with \(\pi\circ e\), and takes
\(B=\pi(x)A\pi(x)^{-1}\). The intertwining relation carries over because the
determinant is invariant under \(e\). Transport by this representation
equivalence preserves the twisted distribution. The change of variables
along \(e\) then transports the measure and the test function.

This follows from the twisted trace used in Henniart and Herb,
*Automorphic Induction for GL(n) (over Local Non-Archimedean Fields)* (1995),
§§3.7–3.9. It applies to the change of basis in the lower group when the
restriction embedding is carried to local coordinates.
