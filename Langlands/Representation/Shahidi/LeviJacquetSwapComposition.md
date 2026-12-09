# Jacquet pullback under successive adjacent swaps

Let \(F\) be a \(p\)-adic field with its canonical topology. Take three smooth
representations of general linear groups over \(F\), written \(A,B,C\), with
positive ranks. Juxtaposition denotes normalized parabolic induction in
the indicated order. Given intertwining maps \(U:AB\to BA\) and
\(V:AC\to CA\), `leviJacquetSwapComposition` defines the linear map
\(A(BC)\to(BC)A\) along
\[
 A(BC)\simeq(AB)C\longrightarrow(BA)C\simeq B(AC)
 \longrightarrow B(CA)\simeq(BC)A .
\]
The two induced maps use \(U\) and \(V\) in the adjacent pair and the identity
on the singleton. The rank identifications preserve matrix entries.

For `leviJacquetSwapComposition_pullback`, the three original factors are
of Whittaker type for the standard characters from one unitary additive
character \(\psi\), and their inducing Whittaker forms are nonzero. Use
rectangular product measures from a common additive Haar measure on \(F\).
Supply the stabilized Jacquet forms for \(AB,BA,AC,CA,BC\) and for each
bracketing in the display. If \(U\) and \(V\) pull back the corresponding
inner forms by scalars \(d_1\) and \(d_2\), the displayed composite pulls
back the form on \((BC)A\) to \(d_1d_2\) times the form on \(A(BC)\).

The proof applies `nestedLeviJacquetFunctional_eq` at the three regroupings.
At each adjacent swap, `twoBlockLeviJacquetFunctional_inducedMapRank` gives
the pullback on the outer form, with scalar \(1\) in the unchanged slot.
Evaluating these identities in order gives the product of the scalars.
This is the Jacquet-functional part of the multiplication argument in
Shahidi, *On Certain L-Functions*, §3.2, and *Fourier Transforms of
Intertwining Operators and Plancherel Measures for GL(n)*, pp. 103–104,
using the integral convention of equation (0.2) with Levi stabilization.
