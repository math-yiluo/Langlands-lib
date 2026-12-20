# A positive unipotent transition for a simple reflection

Let \(H\) be the vector of a regular Cartan point, and let \(f\) be the sum
of the negative tangents of a family of `KostantRootMaps`. Assume that the
Weyl group order is a unit in the field. For a simple root \(\alpha\), write
\(E,F\) for the linked tangents of weights \(\alpha,-\alpha\), put
\(C=d\alpha^\vee(1)\) in the ambient Lie algebra, and set \(t=d\alpha(H)\).
The theorem `PinnedOrbit.simple` produces \(g\in U^+(k)\) with
\[
 \operatorname{Ad}(g)(H+f)=H-tC+f.
\]

## The possible weight shifts

Apply `KostantRootAction.firstOrder` with vector \(-tE\). This gives a
point \(g\) of the root subgroup, contained in the positive unipotent
subgroup by positivity of the simple root. With \(A=\operatorname{Ad}(g)\),
its estimate on a weight vector \(v\) reads
\[
 Av-v-[-tE,v]\in\sum_{j\ge 2}\mathfrak g_{\beta+j\alpha},
 \qquad v\in\mathfrak g_\beta.
\]
Reducedness eliminates all weights \(j\alpha\) for \(j\ge 2\).
In particular, on the weight-zero vectors \(H,C\) the estimate is an
equality with zero remainder. Using \([H,E]=tE\) and \([C,E]=2E\) gives
\[
 AH=H+t^2E,\qquad AC=C+2tE.
\]

For a different simple root \(\gamma\), the weights
\(-\gamma+j\alpha\) with \(j\ge 1\) are all absent. Equality to zero is
excluded by distinctness and reducedness. If one were a root, then
\(\gamma-j\alpha\) would be a root and would remain positive by the root
base lemma `IsPos.add_zsmul`. Its height \(1-j\) rules this out.
The shift estimate `shifted_of_firstOrder`, including \(j=1\), now shows
that \(A\) fixes the corresponding negative tangent.

## Determining the last term

The rank-one relation gives \([E,F]=C\). Applied to \(F\), the estimate
leaves only
\[
 AF=F-tC+R,\qquad R\in\mathfrak g_\alpha.
\]
Hence \([C,R]=2R\) and \([E,R]=0\), the latter because its weight is
\(2\alpha\). Since \(A\) preserves \([C,F]=-2F\), expansion yields
\[
 0=[C+2tE,F-tC+R]+2(F-tC+R)=4(R+t^2E).
\]
The reflection in \(\alpha\) has order two, so invertibility of \(|W|\)
allows cancellation of \(4\). This is the algebraic calculation in
`quadratic`. Thus \(Af-f=-tC-t^2E\). Adding the formula for \(AH\)
cancels the quadratic terms and proves the transition.
