# Holomorphic extension of the normalized Borel constant term

`kpExceptionalConstantTermHolomorphyKFinite` proves
`KPExceptionalConstantTermHolomorphyKFiniteStatement` by applying the extension
theorem for flat families to the constant term of the given continuation `Eis`.

Fix a section \(f\) finite under the archimedean compact subgroup. Apply
`kpExceptionalFlatConstantTermHolomorphyKFinite` with the given exceptional
character, completed L-functions and normalizing factor \(C\). This gives a
neighbourhood \(W\) of zero before we choose the evaluation point \(g\).
For each \(g\) it supplies a holomorphic function \(H\) on \(W\) that represents
the normalized value of any meromorphic continuation of the flat constant term.

Take the scalar function
\[
  \psi(\nu)=\operatorname{CT}_B(\mathrm{Eis}(\nu,f))(g).
\]
By `kpContinuedConstantTermMeromorphyKFinite`, this function satisfies
`IsMeromorphicOn` with the original regular domain \(U\). At dominant parameters
in \(U\), apply the defining agreement of `Eis` to `flatBorelFamily` through
\(f\), using `isFlatBorelFamily_flatBorelFamily`. Rewriting inside the Borel
constant term gives exactly the required agreement for \(\psi\). Hence
\(C(\nu)\psi(\nu)=H(\nu)\) throughout \(W\cap U\), with the same \(W\) for
every \(g\).
