# Stable projection for the normalized orbital integrals

`Langlands.Stabilization.Ordinary.Local.StableOrbitalMatchingStatement`
constructs the projection used when testing the stable part of a germ.
It concerns the [local orbital integrals](../../../Endoscopy/Global/LocalOrbital.md)
at a place of a number field. In Arthur, *A stable trace formula I*,
§1, pp. 17–18, orbital integrals use discriminant normalization.
The application in *A stable trace formula III*, §3, pp. 36–38, needs
stable evaluation on the diagonal alongside the ordinary evaluations.

Let \(H\) be `LocalTestData` with orbital measures \(\mu\), convergence
on its test space and a choice \(R_{i,x}\) of representatives for the
rational orbits in each strongly regular geometric class of component
\(i\). The source \(A\) uses `Measures.tests` and the target \(B\) uses
`Measures.stableTests`. Both use the same functions. In this statement
stable summation is **within each component**. For the projection of a
single group one takes one component. No stable summation across distinct
inner forms is asserted.

Write \(w_i(x)\) for the positive square root of the normalized absolute
value of the Weyl discriminant and \(O_i(y,f)\) for the classical integral.
The `stableRows` matching is defined at every target index \((i,x)\) by
\[
  \sum_{y\in R_{i,x}}\frac{w_i(x)}{w_i(y)}
      \bigl(w_i(y)O_i(y,f)\bigr).
\]
This is the stable integral for the specified representatives. The result
uses fixed choices. With coherent measures, independence follows separately
from `Measures.stable_independent`.

These rows determine a unique transfer \(T:A.Q\to B.Q\). It is onto and
sends the class of each test function to the class of the same function.
All target evaluations together determine the quotient and detect vanishing
at any filter. For every invariant \(p\) constant on geometric classes in
each component, every source index in a row has the same invariant as its
target. Hence the rows shrink for the pullback \(L\) of any filter under
\(p\), and
\[
 T^*(\operatorname{geometricAt}(B,L))
    \subseteq \operatorname{geometricAt}(A,L).
\]
If the local test quotient of \(A\) is finite dimensional and \(g,h\)
are ordinary germ maps for \(A,B\) at \(L\), respectively, then
\(gT^*=T^*h\) on the span of the stable regular evaluations over a single
set in \(L\). This is a conclusion about ordinary germs on the two orbital
quotients. Existence of germ maps and expansions of weighted orbital
integrals are separate questions.
