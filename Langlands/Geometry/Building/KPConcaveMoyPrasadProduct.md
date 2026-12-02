# Sign product for positive torus depth

`DepthMoyPrasadProductStatement` states the set product
\[
G(K)_{x,f}=U^-_{x,f}\,T(K)_{f(0)}\,U^+_{x,f}
\]
over the maximal unramified extension \(K=F^{\mathrm{ur}}\) of a
nonarchimedean local field, using the minimal congruent filtration of the
centralizer torus \(T\). The point \(x\) belongs to the supplied apartment,
and the concave function \(f\) has values in `DepthIndex` and satisfies
\(f(0)>0\). A generic cocharacter \(\nu\) of the maximal split torus defines
the sign of every relative root. `BuildingData.concaveRootSpan` generates the
positive or negative factor from the filtrations \(U_{b,x,f(b)}\) of all
roots of that sign.

Kaletha–Prasad Proposition 7.3.12(3) describes the two sign factors as ordered
products over indivisible roots. Each root block for \(b\) uses the filtration
at \(f(b)\) and, when \(2b\) is a root, the filtration at \(f(2b)\). Generating
a subgroup from all roots of the same sign includes both terms. Parts (4) and
(5) give the product for the root-generated group at \(f(0)>0\). The torus
component of that group lies in \(T(K)_{f(0)}\) by Lemma 7.3.16. Including this
torus filtration in the generators gives the displayed product for
`depthMoyPrasad`. The equality in Lean is an equality of subsets of \(G(K)\).

Sources are Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Definition 7.3.3, Proposition 7.3.12 and Lemma 7.3.16, printed pp. 247,
250–252 (PDF pp. 278, 281–283), with the depth conventions of their
*Corrections and additions* of 1 November 2024, corrected §1.6 (PDF pp. 21–22).
