# A basis of the skew centralizer of the twisted sign

`Langlands.Endoscopy.Real.realEllipticOddRoots` proves
`RealEllipticOddRootsStatement`. It completes the coordinate calculation
in [the statement module](RealEllipticOddRootsStatement.md) for the dual
orthogonal space in the setting of AGIKMS, Appendix E.1. The basis consists
of exactly the operators `generator j`. Their torus weights follow from
`EllipticOddRoots.eigenvector` in that module.

## Dual axes

Write \(B\) for `cross`, \(s\) for the twist and \(c\) for the last sign.
The ordinary axes \(e_i,f_i\) have sign \(r_i\). On the last plane take
\(z_t=(1,ct)\) for each \(t\in\{1,-1\}\). The map `label` sends every
final label indexed by \(i\) to the single axis of sign \(r_i\) on this
plane. The type `Axis` includes both final axes even when some sign has
no ordinary plane.

The vectors \(d_a\) in `dual` exchange \(e_i\) and \(f_i\) on each ordinary
plane and assign \((ct/2,1/2)\) to \(z_t\). The calculation `twist_dual`
gives \(s d_a=t_a d_a\), with \(t_a\) the sign of \(a\). By `cross_single`
these vectors pair with `line` by the Kronecker delta on its `label`. In
particular the final pairing is \((tu+1)/2\) for signs \(t,u\).
The pairings separate vectors (`dual_separates`). They recover the two
ordinary coordinates directly. On the last plane their sum gives the
first coordinate and their difference gives \(c\) times the second.

## Coordinates of a skew operator

For \(X\) in `skewCentralizer r` set
\[
 A_X(a,b)=B(d_a,X d_b).
\]
Skewness gives \(A_X(a,b)=-A_X(b,a)\), hence the diagonal vanishes over
\(\mathbb C\). Since \(s\) is an involutive isometry commuting with \(X\),
\[
 t_a A_X(a,b)=B(s d_a,X d_b)=B(d_a,sX d_b)=t_b A_X(a,b).
\]
Thus entries between different signs vanish (`entry_mixed`).

`ends` applies `label` to both legs of each slot, retaining their order.
The proof `covered` finds a slot for each unordered pair of distinct axes
of the same sign. The two axes on one ordinary plane give a toral slot.
For two ordinary planes, ordering their indices leaves four choices of
axes, the two difference and two sum roots. An ordinary axis and the final
axis of its sign give a short root. Two distinct final axes have opposite
signs. Comparing the seven slot forms and using the strict index order
proves `ends_unique`. Equal ordered pairs imply equal slots, and no pair
occurs in reverse order.

The linear map `coords` reads \(A_X\) at these ordered pairs. If all these
values vanish, the preceding cases and skewness give \(A_X=0\).
Separation gives \(X d_b=0\) for every \(b\). For arbitrary \(x\), skewness
then gives \(B(d_a,Xx)=-B(x,X d_a)=0\) for all \(a\), so another use of
separation yields \(Xx=0\). This proves injectivity, including when
\(m=0\) or one block has no ordinary planes.

## Images of the generators

For a slot \(k\) with endpoints \((u,v)\), the formula `wedge_apply` and
the dual pairings give
\[
 A_{\mathrm{generator}(k)}(a,b)
 =\delta_{a,u}\delta_{b,v}-\delta_{a,v}\delta_{b,u}.
\]
At the endpoints of slot \(j\) the second term vanishes and the first is
\(\delta_{j,k}\). Hence `coords_generator` gives the coordinate unit
vector at \(k\). A function \(x\) on the slots is the image of
\(\sum_k x(k)\,\mathrm{generator}(k)\). The resulting linear equivalence
supplies the basis by `Module.Basis.ofEquivFun`, and the unit vector
calculation identifies each basis element with the prescribed generator.
