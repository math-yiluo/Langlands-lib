# Restricting real regular orbital germs

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.1.11, pp. 489–490, equations (1) and (3) compare two
Levi tests on sufficiently regular orbital integrals near a semisimple
class. Equations (2) and (4) require comparison on geometric distributions
over that class. The following criterion isolates the effect of restricting
the regular indices in this argument.

Let \(E\) be `kRegularValues C` on \(I(C)\otimes\mathrm{Mes}(C)\).
In the common Haar coordinate, `KOrbital.eval_proj` uses the discriminant
square root `targetRoot` and the centralizer index `ArchIntegrals.index`
for the neutral centralizer. For a set \(S\) of strongly regular indices
let \(Z_S\) be the space `kZeroOn S` of families zero on \(S\). For
\(O\) in the K-space let \(N_O\) be `kRegularNull C O`. This uses a
nonnegative smooth function in each component, invariant on regular
orbits and zero on the inverse image of \(O\) under semisimple part.
A null family vanishes wherever that function is less than one.

`KRealRestrictionStatement` states the equality
\[
 E^{-1}(N_O+Z_S)=\ker(\mathrm{kRegularGerm}_{C,O})+E^{-1}(Z_S).
\]
The left side is `kLocalKernel C O S`. A test in it has values zero
on \(S\) near the specified fibres. Indeed one can split any such
family into its restriction to \(S\), extended by zero, and the
remainder. The equality asserts that this splitting can be realized
by **tests**, allowing the values away from the fibres to change.
The summands need not be disjoint.

For \(d\in D_{\mathrm{geom}}(O)\otimes\mathrm{Mes}(C)^*\), write
\(P_d\) for `kLocalPairing C O d`, with
\(P_{\delta\otimes m}(f\otimes n)=m(n)\delta(f)\).
The second assertion is that \(P_d\) agrees on any two tests whose
difference belongs to `kLocalKernel C O S` if and only if it annihilates
the global kernel `kTestKernel C S` of the selected evaluations.
This is a derived localization criterion. It makes no assertion about
which subsets \(S\) detect the invariant quotient or about existence of
representatives for weighted integrals.
