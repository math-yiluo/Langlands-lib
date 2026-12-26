# The two exponential products in a compact diagram: proof

`Langlands.Endoscopy.Weighted.diagramExponentialProduct` proves
[`DiagramExponentialProductStatement`](DiagramExponentialProduct.md). The
theorem `DiagramExponentialProductProof.reduction` derives the statement from
`DiagramIsogenyExpStatement` and `DiagramGeometricExpStatement` (at universe
`0`). The final theorem applies it to
[`diagramIsogenyExp`](DiagramIsogenyExpProof.md) and
[`diagramGeometricExp`](DiagramGeometricExpProof.md). The proof also uses
[`diagramCenters`](DiagramCentersProof.md),
[`exponentialNaturality`](ExponentialNaturalityProof.md) and
[`diagramGeometricClass`](DiagramGeometricClassProof.md).

Notation: $\Omega$ is the separable closure of $F$ and $J$ the given
`DiagramCompactTorus`, with torus $j:R\to E$ in the connected centralizer
$k:E\to H$ of $\epsilon$. The maximally split torus is $b:B\to E$, the
neutral fixed torus is $w:W\to S$, and $\pi:S\to B$ and $s:S\to G$ are the
projection and the inclusion of the integral pair. The neutral fixed torus
also maps by $a:W\to D'$ into the connected twisted centralizer
$i:D'\to G$ (`Q.point.twist.i`).

## The torus data

The structure map of $R$ is affine, by
`isConnectedReductive_of_fieldSplitting` applied to the first component of
`J.maximal`. Isogeny transport is applied to $j$, to $b$, to $\pi\circ w$,
to the quotient map $q=$ `P.R.r` of the comparison and to its degree $n$. Its hypotheses are `Q.pair.redE`, `J.maximal`,
`Q.pair.splitB.1`, `Q.torus.maximal.1`, the positivity and tameness of $n$,
the relation `P.R.right` and the bound `J.bound`. It returns a geometric
point $r$ of $E$ and an isomorphism $c_0$ satisfying `ConjugatesTori`. For
the topologically unipotent $J.u$ (`J.top`) it also gives a rational Lie
vector $Y_R$ of $R$ with these properties:

* the image $Y_0=dj(Y_R)$ is topologically nilpotent in $E$, and its
  exponential is $u_1=j(J.u)$;
* for the conjugator $(r,c_0)$ there are a vector $X_0$ of $B$ with
  $r\cdot Y_0=db(X_0)$ and a point $t$ with $r u_1 r^{-1}=b(t)$;
* there is a function $f$ with $f(0)=1$ and $\chi(t)=f(d\chi(X_0))$ for
  every character $\chi$;
* there is an exponential pair $(Z_0,a_0)$ of $W$ with
  $d(\pi\circ w)(Z_0)=X_0$ and $(\pi\circ w)(a_0)=t$.

By `diagramCenters` the map `diagramFirstCoordinates` is bijective. The
lemma `exists_firstCoordinates` therefore gives $(x,y)$ whose first
coordinates are `R.tangent.symm X₀`, so `R.tangent` sends them to $X_0$.
Since `R.forward` identifies `R.inverse.symm` with $d(\pi\circ w)$, one
gets `R.inverse X₀ = Z₀`.

## The pinned group

Put $Y=d(A^{-1})(Y_0)$ and $u=A^{-1}(u_1)$ for the isomorphism
$A=$ `A.left` from the pinned group to $E$. The first two parts of
`exponentialNaturality` for the morphism $A^{-1}$ give `nilpotent` and
`logarithm`. Composition and identity lemmas for points, rational points
and Lie maps (`affinePointsTarget_comp`, `map_comp`, `map_id`,
`targetMapLinear_comp_apply`, `targetMapLinear_id_apply`) give
$A(u)=u_1$ and $dA(Y)=Y_0$. Then `displacement` reduces to `J.unipotent`.
The field `represents` is the equation $r\cdot Y_0=db(X_0)$ rewritten with
the coordinates of $X_0$, which is the definition of `sourceVector`.

## The endoscopic product

Put $c=(\pi\circ w)(a_0)\,e$, so `projection` holds by definition. Since $k$
factors through the fixed points of the adjoint automorphism
(`Q.pair.neutral`, via `connectedFixed_comp_eq`) and `Q.pair.acts`, $k(r)$
commutes with $\epsilon$. By the naturality of the twisted rational map
(`twistRationalMap_natural`) and `J.unipotent`,
$$
  (k\circ b)(t)=k(r u_1 r^{-1})=k(r)\,u_0\,k(r)^{-1}.
$$
`Q.pair.epsilon` gives $(k\circ b)(e)=\epsilon$, so
$(k\circ b)(c)=k(r)u_0k(r)^{-1}\epsilon$. The group lemma `conj_product`
uses the commutation and $\gamma=u_0\epsilon$ to show that conjugation by
$k(r)^{-1}$ returns $\gamma$. This is `product`.

For `characters`, the lemma `diagramGeometricValue_mul` shows that
character values are multiplicative in the point, by
`CocharacterDatum.characterValue_mul`. Hence
$\chi(c)=\chi(e)\chi(t)=\chi(e)f(d\chi(X_0))$. The identity `R.evalB` turns
$d\chi(X_0)$, with $X_0$ the tangent image of the first coordinates of
$(x,y)$, into the toral point of these coordinates. By definition this is
`L.sourcePoint x y χ`.

## The original group

The group $G$ is smooth and hence locally of finite type. The second part
of `DiagramGeometricExpStatement` for $G$ transports the exponential pair
$(Z_0,a_0)$ along $s\circ w$. Since `targetVector` is the image under
$d(s\circ w)$ of `R.inverse` of the tangent image of $(x,y)$, this image is
$d(s\circ w)(Z_0)$, which proves `exponential`. The square
`Q.torus.square` gives $(s\circ w)(a_0)=i(a(a_0))$, so the point lies in
the image `Q.point.twist.N`. This is `centralizer`.

By `J.centralizer` the centralizer of $\gamma$ is the image of the
commutative group $R(\Omega)$, so it is commutative. The second part of
`diagramGeometricClass` is applied with conjugator $k(r)^{-1}$, point $c$
and lift $w(a_0)$. Here $\pi(w(a_0))e=c$, and the lift gives the geometric
pair for $s(w(a_0))=(s\circ w)(a_0)$, which is `matching`.

The theorem `reduction` carries the option `maxHeartbeats 1600000`,
because its elaboration exceeds the default heartbeat limit.
