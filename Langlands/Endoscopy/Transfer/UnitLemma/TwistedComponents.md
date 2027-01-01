# Central representatives for the components of the fixed torus

`TwistedComponentsStatement` expresses the quotient comparisons of Waldspurger, *L’endoscopie tordue n’est pas si tordue*, §5.6 (pp. 64–65) and the proof of §5.7(ii), formula (3) (p. 67), in the torus of an unramified diagram. It assumes a pinning as in `DiagramReference.HasPinning` and a `DiagramUnramified` with twisted point \(\eta\). This is the version in the moving torus \(S\). The comparison with the original pinned torus is separate.

Use geometric points throughout. Write \(H=S^\eta\), \(W\) for the image of the connected fixed torus, \(L\) for the fixed center, \(N=G_\eta\) for the connected centralizer and \(I=LN\). Then \(L\subseteq H\subseteq I\) and \(H\cap N=W\). Intersecting \(W\) with the ambient unramified integral subgroup \(K\) gives precisely the image of the unramified integral points of its model.

There is a surjection \(q:I\to C\) to a finite abelian group with kernel \(N\). Every element of \(C\) has a representative in \(L\) of finite order prime to the residue characteristic. All such representatives belong to \(K\) and are fixed by inertia. Thus restriction to \(H\) realizes \(H/W\) on the same group \(C\). On the prime-to-residue-characteristic torsion in \(L\), the kernel is the intersection with \(W\cap K\).

The comparisons use the fixed torus decomposition of `Weighted.DiagramTorusComponentsStatement`, the central lifts of `Weighted.TwistCentralLiftsStatement` and integrality of central torsion in a reductive model.
