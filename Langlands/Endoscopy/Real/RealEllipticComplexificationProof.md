# Complexifying a signed real plane chart

`Langlands.Endoscopy.Real.realEllipticComplexification` proves
[`RealEllipticComplexificationStatement`](RealEllipticComplexificationStatement.md).
For any $m\geq 0$, $d\in\mathbb R^\times$ and tuple of signs $s$, it constructs
an element of `ComplexChart e` from a given [real chart](RealEllipticSignatureStatement.md)
$e$. The existence of the real chart is the only input about the signature.

## Extension and conjugation

Write $z_i(a)$ for coordinate $i$ of $e$ on a real vector $a$. The map

$$
f(a)_i=\bigl(z_i(a),s_i\overline{z_i(a)}\bigr)
$$

is real linear. In `extend_coordinates`, the complex linear map $F$ sends each
complex standard basis vector to the value of $f$ on the corresponding real
basis vector. Expanding a real vector in the two bases gives
$F(\operatorname{realVector}(a))=f(a)$, since a real scalar and its complex
image act identically on the pairs.

Write a complex vector as $a+\mathrm i b$ using its coordinatewise real and
imaginary parts. Then $F(a+\mathrm i b)=f(a)+\mathrm i f(b)$. On each pair the
conjugate-linear operation

$$
(u,v)\longmapsto (s_i\bar v,s_i\bar u)
$$

fixes the values of $f$, since $s_i$ is real and $s_i^2=1$.
`extend_conjugation` checks both possible signs and obtains
$\operatorname{descent}_s(F(a+\mathrm i b))=f(a)-\mathrm i f(b)=F(a-\mathrm i b)$.

## The bilinear form and bijectivity

On real vectors $a,b$ put $w_i=z_i(a)\overline{z_i(b)}$. The contribution of
pair $i$ to `cross` is

$$
s_i(w_i+\overline{w_i})=2s_i\operatorname{Re}(w_i).
$$

Summing gives the signed real form embedded in $\mathbb C$. By `e.isometry`
this is the real ambient pairing. Expanding the [ambient formula](../Classical/EvenOrthogonal.md)
shows that its image in $\mathbb C$ is the pairing with parameter `complexUnit d`
on the two embedded vectors. This proves `cross_real`.

`cross_isometry` expands the first argument as $a+\mathrm i b$ and uses
linearity of `cross`, $F$ and the ambient form in that argument. Both forms
are symmetric, so exchanging the arguments allows the same calculation in
the other slot. Hence $\operatorname{cross}(Fx,Fy)=B(x,y)$ for all complex
vectors, where $B$ denotes the complex ambient pairing.

If $Fx=Fy$, this identity gives $B(x,z)=B(y,z)$ for every $z$.
[`form_nondegenerate`](../Classical/EvenOrthogonalGeometry.md) gives $x=y$.
The coordinate equivalence [`torusPairs`](RealTorusStatement.md) shows that
the source and target have equal finite complex dimension. Thus $F$ is also
surjective. `LinearEquiv.ofBijective` bundles it into the equivalence required
by `ComplexChart`, with the three identities proved above.
