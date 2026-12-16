# Twisting a torsor by a commuting left action

`Langlands.GroupScheme.FppfTorsor.twistedTorsorStatement` proves
`TwistedTorsorStatement` from [TorsorTwist](TorsorTwist.md). Let \(H,G\) be
group schemes affine over an arbitrary scheme \(S\). Let \(P\) be a left
fppf \(H\)-torsor and \(R\) a left fppf \(G\)-torsor with a left \(H\)-action
commuting with \(G\) on all tests. The proof constructs a left fppf
\(G\)-torsor \(Q\) and a map \(q:P\times_S R\to Q\) satisfying
\[
 q(hp,hr)=q(p,r),\qquad q(p,gr)=gq(p,r),\qquad
 (\mathrm{pr}_1,q):P\times_S R\xrightarrow{\sim}P\times_S Q.
\]

## Equivariant maps

The construction takes the diagonal convention from `IsTwist` and uses
the unique translation between points of \(P\) to extend prescribed values.
`Twist.Family P R T` describes an equivariant map over \(T\) by its values
\(x(t,a)\in R(W)\) for all \(S\)-maps \(t:W\to T\) and \(a\in P(W)\).
The values are natural in \(W\) and satisfy \(x(t,ha)=h x(t,a)\).
Restriction in \(T\) gives the presheaf `Twist.sections`.

Given \(p\in P(T)\), evaluation at \((\mathrm{id}_T,p)\) determines the
whole family. Indeed, for every \(t,a\) there is a unique \(h\in H(W)\)
with \(h(t^*p)=a\). For \(r\in R(T)\), `Twist.pair p r` assigns the value
\(h(t^*r)\). Uniqueness of \(h\) gives naturality and equivariance.
`pairEquiv` and `restrict_pair` yield the bijection with \(R(T)\) and
its compatibility with restriction.

`Twist.isSheaf` proves fppf descent for families. For a matching family on
a covering sieve of \(T\), fix \(t,a\) and pull the sieve back along \(t\).
The local values at the restrictions of \(a\) glue uniquely to a point
of \(R(W)\) by subcanonicity. Uniqueness of these gluings proves
naturality and equivariance of the assembled values. Evaluating on arrows
of the original sieve recovers the matching family.

## Representability and the class map

On any \(U\to S\) carrying a point of \(P\), `localModel` combines
`pairEquiv` with the adjunction between composition and pullback in slices.
Thus \(R_U\) represents the restriction to schemes over \(U\).
For an affine chart \(U\) of \(S\), the fppf cover \(P_U\to U\) has affine
source by `FppfTorsor.affine`. Over \(P_U\) the projection to \(P\) gives
a point, and \(R_{P_U}\) is affine by the same affineness result.
`affineChart` therefore applies
`FppfQuasiAffineRepresentabilityDescent.exists_representableBy_of_baseChange`
to descend representability to \(U\). `LocalRepresentation.exists_representation`
glues the representatives over the affine open cover, giving a scheme \(Z\)
representing the sheaf on the full slice over \(S\).

`Twist.quotient` takes the family defined by the two universal projections
on \(P\times_S R\) and uses the representing bijection to obtain \(q\).
On every test, \(q(p,r)\) corresponds to `pair p r`. The value of this
family at \(hp\) is \(hr\), proving diagonal invariance. For fixed \(p\),
the map \(r\mapsto q(p,r)\) is bijective by `pairEquiv`. Hence the map
\((\mathrm{pr}_1,q)\) is bijective on every test and is an isomorphism by
Yoneda. `cartesian` expresses the resulting pullback square of schemes.
Since \(P\to S\) is affine and fppf, it is fpqc. Flatness, local finite
presentation and surjectivity of \(Z\to S\) descend along this cover from
\(P\times_S R\to P\), a base change of \(R\to S\).

## The torsor action

`Twist.act` applies \(G\) to the values of a family. Commutation with \(H\)
preserves equivariance. For two families \(x,y\) over \(T\), evaluate on the
projections from \(T\times_S P\) and take the unique \(G\)-point carrying
the first value to the second. Any two choices of the \(P\)-coordinate
over a common test with the same \(T\)-coordinate differ by \(h\in H\) on
that test. Both values change by this same \(h\), so commutation and
uniqueness leave the translating \(G\)-point unchanged.
`CocycleTorsor.exists_desc` descends it along the effective epimorphism
\(T\times_S P\to T\). Pulling the relation back along arbitrary pairs
\((t,a)\) proves that the descended point carries \(x\) to \(y\).
Uniqueness follows after pulling back to \(T\times_S P\).

This gives `PresheafTorsor.Action` on the sheaf. Its `representedAction`
and `representedAction_leftSMul_isIso` give the action on \(Z\) and the
invertible shear defining a torsor. Evaluating the translated family at
\(p\) gives \(gr\), proving the required \(G\)-equivariance of \(q\).
Together with the descended structure map this defines \(Q\) over \(S\).
