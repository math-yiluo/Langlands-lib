# Transport of the norm diagram

`Langlands.Endoscopy.MW.leviNorm` proves [the forward square](LeviNorm.md)
in the coordinates of `NormChart`. The calculation uses right conjugation,
$C_\alpha(x,p)=x^{-1}p\alpha(x)$.

## Changing the parameters

For an inclusion $j(p)=i(p)z$, base change of the twist identity gives
$i(\beta(a))=z\alpha(i(a))z^{-1}$. Thus
$j(C_\beta(a,p))=C_\alpha(i(a),j(p))$. The inclusion commutes both with
scalar extension and with the coefficient action since $i$ and $z$ are
rational. Write $S,S'$ for the two source torus inclusions. If the pinning
changes by $x$, the torus identification is $s$, and the origin translates
by $u$, the two alignment identities give
$$
j(C_\beta(a,S(t)e))=C_\alpha(xi(a),S'(s(t)u)e').
$$
Here $e'$ is the new source origin. This is `move`, which only needs the
intertwining of conjugation and the rule $j(bp)=i(b)j(p)$. Apply it also on
the endoscopic side. The torus square identifies the new endoscopic parameter
with $\xi_N(s(t)u)$. This proves `Aligned.related`. Applying it after scalar
extension gives `Aligned.fiber`, and restricting the latter gives the assertion
for strongly regular pairs.

## Classes and descent

`SimultaneousTransfer.normClass` shows that any two source matches of the
same target are conjugate. Conversely, multiplying a source conjugator on the
right keeps the point in the same fiber. Together these give the asserted
orbit description.

For a coefficient automorphism that carries the Levi diagram, `move` applies
with the coefficient actions on the two groups. Every transformed parameter
and both conjugators can be recovered since $t\mapsto s(t)u$ and the two
translated group automorphisms are bijective. This gives equality of the
transported Levi class images even when they are empty. For a nonempty Levi
image, take one matching point. Its inclusion and the inclusion of its Galois
translate give two ambient orbit descriptions, exchanged by the coefficient
action. This proves equivariance on that image without a further descent
hypothesis on the ambient diagram.

Finally the geometric extension of a rational endoscopic point is fixed.
Class uniqueness therefore makes every Galois conjugate of a matching source
point conjugate to it. Transport its conjugator by the inclusion to obtain
the ambient assertion. The proof uses the coefficient comparison on geometric
points to express both conclusions as `SimultaneousTransfer.InvariantClass`.
