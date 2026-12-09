# Vandermonde-normalized matrix radial trace formula

Let \(T\) map the enveloping algebra of \(\mathfrak{gl}_n(\mathbb C)\)
linearly to a commutative complex algebra. At Cartan coordinates \(a_i\)
with unit differences, assume
\(a_j T(E_{ij}v)=a_iT(vE_{ij})\) and \(T(E_{ii}v)=D_iT(v)\).
The \(D_i\) are commuting derivations with \(D_i a_j=\delta_{ij}a_j\).
Write \(\delta=\det(\operatorname{vandermonde}(a))\), \(E=(E_{ij})\),
and \(C_r=\operatorname{tr}(E^r)\), the Gelfand element `VermaCentral.gel`.
For \(z\) commuting with the \(E_{ij}\), `MatrixRadialTraceFormulaStatement`
asserts

\[
   \delta\,T(C_r z)=q_r(D)\bigl(\delta\,T(z)\bigr),
\]

where `matrixRadialPolynomialSymbol` defines \(q_r\).

`matrixRadialTraceRecursion` gives the recursion on \(T((E^r)_{ii}z)\).
By `matrixVandermonde_logDerivative`, multiplication by \(\delta\)
incorporates the diagonal part of the root correction into the derivative.
The normalized recursion therefore has the form in
`matrixRadialSymbolSpecialization` with initial value \(\delta T(z)\).
Summation of its entries proves `matrixRadialTraceFormula`.
