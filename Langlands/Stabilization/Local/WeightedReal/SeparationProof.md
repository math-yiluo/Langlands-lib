# Separation of real logarithmic germs

`Separation.separation` proves `SeparationStatement` of `Separation`,
the lemma and two variants of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, V.2.3, printed pp. 499–502 (PDF
pp. 526–529). The proof uses the ray argument of p. 500, then restricts
to a generic affine line for the independence argument.

## Modules

* `RayPolynomial`: polynomial asymptotics in $t$ of the logarithmic
  factors along $e^{-t}Y$ (`RayPolynomial.factor`) and the constant
  term determined by a finite limit (`RayPolynomial.eval_zero`).
* `RayLimit`: the germ estimate gives the limit $z$ along every regular
  ray (`ray_limit`).
* `SeparatingLine`: an affine line $H+tW$ on which the zeros of the
  forms are distinct within each permitted list and, within the lattice
  class, coincide only for roots equal up to sign
  (`exists_separating_line`).
* `LogIndependence`: an expression affine in each of finitely many
  variables that vanishes on the curve $(\log(t-p))_p$ for large $t$
  vanishes identically (`SquarefreeExpression.vanish_atTop`).
* `SeparationProof`: the combination below.

The source proves its independence statement (2) by induction on the
number of lists, approaching one wall of a chamber at a time. Here the
restriction to one generic line replaces the walls by the distinct
points $p_a$, and the induction runs over these points instead.

## The proof

Choose a logarithmic representative $v$ of the given germ. By induction
on the span, `presentation` keeps track of one expression $F$ in real
variables indexed by roots. It has the following properties.

* $F(0)=0$, since each product has positive length. Only roots occurring
  in the specified lattice class affect its value.
* For the scaled linear forms $x_a$, substitution of
  $\log|\exp x_a(Y)-\exp(-x_a(Y))|$ gives $v(Y)$.
* On a regular ray $e^{-t}Y$, the function $v$ has a polynomial
  approximation in the sense of `RayPolynomial`. The constant term is
  $F((\log|2x_a(Y)|)_a)$. This follows by taking the product of the
  linear approximations $\log|2x_a(Y)|-t$ and then forming the same
  linear combinations.
* If each list has distinct indices $p_a$ within that list, substitution
  of $c_a+X_{p_a}$ gives an expression affine in each $X_p$ separately.

By `ray_limit`, the hypothesis of equivalence to $z$ forces the ray
limit of $v$ to be $z$ for every regular $Y$. `RayPolynomial.eval_zero`
therefore gives the exact identity $F((\log|2x_a(Y)|)_a)=z$ on the
regular set.

Use `exists_separating_line` to choose $H,W$ such that every form has
nonzero slope on $H+tW$. Let $p_a=-x_a(H)/x_a(W)$. The $p_a$ are
distinct within each list, and among roots occurring in the specified
class, equal $p_a$ imply equality up to sign. For all sufficiently
large $t$ the point on the line is regular and `linear_on_line` gives

$$
\log|2x_a(H+tW)|=c_a+\log(t-p_a),\qquad c_a=\log|2x_a(W)|.
$$

Apply `SquarefreeExpression.vanish_atTop` from `LogIndependence` to
$F((c_a+X_{p_a})_a)-z$. The identity holds for every substitution for
the variables $X_p$. Given any sign-invariant values $y_a$, take
$X_{p_a}=y_a-c_a$ on the occurring roots. This is well-defined because
$c_a$ is also sign-invariant. Consequently $F(y)=z$ for every such $y$.
The zero substitution gives $z=0$. The original group logarithms are
sign-invariant too, giving $v=0$ pointwise and hence zero for the
original almost everywhere germ.
