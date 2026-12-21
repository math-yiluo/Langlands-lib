# A common denominator for the two reflection multipliers

`arthurMultipliers` proves `ArthurMultipliersStatement` for the scalars
in the decomposition of AGIKMS §A.6, p. 151. Denote the induced mixed
and pure pairs by \(U\) and \(V\). For a pair \(W\) let \(d_W(t)\)
be the Euler determinant on the inertia-fixed kernel of monodromy.
The proof uses `spectralReciprocal` to obtain this entire function and
a point where it does not vanish. No assumption on the size of the
Frobenius eigenvalues is needed.

For a shift \(c\), `determinant` and `eps` form the products

\[
 D_c(s)=d_U(c+s)d_V(c+2s),\qquad
 E_c(s)=\epsilon(c+s,U)\epsilon(c+2s,V).
\]

The shift uses `ReciprocalEntire.shift`. The substitution \(s\mapsto 2s\)
in `twice` preserves nontriviality by taking half a point of nonvanishing.
`ReciprocalEntire.mul` then gives nontriviality of the product, including
the product \(D_0D_1\). Each \(E_c\) is an entire unit by composition
of `Tower.epsilon` with the two affine maps.

`modified_eq` rewrites each modified gamma factor using the Euler
determinants at its argument and at that argument plus one.
`product_eq` combines the factors at weights one and two to give
\(H=E_0D_0/D_1\). Only identities for total inversion and commutative
multiplication are used here, so the formula for the chosen representatives
also holds at zeros of the Euler determinants.

Set \(k=\lambda^{-1}E_{1/2}\), the left scalar. The same-Levi multiplier
is \(H/E_{1/2}\), so multiplying it by \(k\) gives the Weyl multiplier
by cancellation of the unit \(E_{1/2}\). The proof takes

\[
 D=E_{1/2}D_1,\qquad Q=E_0D_0,\qquad P=kQ.
\]

Thus the same-Levi and Weyl multipliers are \(Q/D\) and \(P/D\),
respectively. At a point where \(D_0D_1\) is nonzero, all three of
\(D,P,Q\) are nonzero. This establishes the entire quotient formulas
without dividing by an Euler factor at any chosen regular point.
