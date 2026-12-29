# Imaginary determinant twists of complex Hilbert GL parameters

The complex GL blocks of the inducing data in AGIKMS §1.7 use the
normalized absolute value $|z|_{\mathbb C}=\|z\|^2$. The twist
`complexTwist n s hs` on $\mathrm{GL}_n(\mathbb C)$ uses
$\|\det g\|^{2s}$ for $\operatorname{Re}s=0$. This follows from the
character formula with angular weight zero and exponent $s$.
Its absolute value is one and it is trivial on $\mathrm U(n)$.

`IsComplexHilbertParameter.twist` identifies a parameter of the twisted
irreducible unitary Hilbert action. Each character is multiplied by the
weight-zero character of exponent $s$, so its weight stays the same
and its exponent increases by $s$. `IsBoundedComplex.twist` proves that
a bounded list remains bounded.

The proof is derived from compact-finite standard modules and
`BlockChange.exists_map`. For a change matching an equivalence $e$ on
the standard modules, `IsComplexHilbertParameter.change` takes the
original nonzero standard intertwiner $A$ and forms $m A e^{-1}$ with
the injection $m$ into a function block for the changed Hilbert action.
The latter block comes from `exists_irreducibleAdmissibleBlock`. The
equivalence and injection preserve nonvanishing. Their compact and
Lie identities give the two equivariance conditions for this map.

For a character $\eta$ of $\mathbb C^\times$ specified by complex
character data, `complexDetEquiv` multiplies the functions by
$\eta(\det g)$. Its inverse uses the reciprocal character. The two
maps come from `ComplexDeterminantTwist.kFiniteDetMul`, with the position
characters multiplied and divided in order. Right translation commutes
with this equivalence for a compact element in the kernel of the
determinant character. `rightDerivative_detMul` gives the required
scalar correction to the Lie action. Multiplication of the list by a
fixed character preserves Langlands order. Applying the change theorem
with the identity substitution gives the asserted twist.
