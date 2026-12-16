# Complex intertwiners of marked real elliptic embeddings

`Langlands.Endoscopy.Real.realEllipticStable` proves
[`RealEllipticStableStatement`](RealEllipticStableStatement.md).
For the supplied charts $E,F$, each complex orthogonal map $g$ intertwining
all the marked rotations has a unique expression
$$
g=(F^{-1}E)\,r_E(a),\qquad a\in(\mathbb C^\times)^{m+1}.
$$
Here $E,F$ also denote the coordinate maps. No determinant condition is imposed on $g$. The argument also works
for a single pair ($m=0$).

## Passing to the common coordinates

Set $A=FgE^{-1}$. The intertwining equation and `rotate_apply` show that
$A$ commutes with every `scale` action, which sends the $i$th pair
$(u,v)$ to $(a_i u,a_i^{-1}v)$. The isometry identities of both charts
and of $g$ show that $A$ preserves `cross`, the sum over all pairs of
$uv'+vu'$.

## Determining one pair

Fix $i$ and write $e_i,f_i$ for the vectors supported at $i$ with values
$(1,0)$ and $(0,1)$. Use the torus point with value $2$ at $i$ and $1$
elsewhere for $e_i$, and its inverse for $f_i$. In both cases the chosen
vector has eigenvalue $2$. By commutation its image has the same eigenvalue.
Every other pair is fixed by that torus point, so the image vanishes there
(`image_axis`). Within pair $i$ the other line has eigenvalue $1/2$, forcing
its coefficient to vanish too. Thus $Ae_i=p e_i$ and $Af_i=q f_i$.

`cross_single` evaluates the pairing against a vector supported at $i$.
Pairing the two images gives $pq=1$. In particular $p$ defines a complex
unit with inverse $q$. For any $x$ with $x_i=(u,v)$ and $(Ax)_i=(U,V)$,
pairing $Ax$ with $Af_i$ and $Ae_i$ gives
$$
qU=u,\qquad pV=v.
$$
Consequently $(U,V)=(pu,qv)$, which is `scale_at`.

## Returning to the original space

Taking $a_i=p$ from each pair gives $A=\operatorname{scale}(a)$.
The formulas `transition_apply` and `rotate_apply` now identify $g$ with
`E.transition F * E.rotate a` by comparing their values in $F$ coordinates.
Left cancellation of the transition and `E.rotate_injective` give uniqueness.
