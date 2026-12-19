# Rational transporter classes and Levi conjugacy of Lie endpoints

`Langlands.Endoscopy.Weighted.GeometricLie.rationalClassComparison` proves
[`ClassStatement`](GeometricLie.md). The hypotheses are those of the
statement: $K/F$ is Galois, possibly infinite; $M$ is affine and locally of
finite type over $F$; $G$ is affine over $F$; $i:M\to G$ is a homomorphism;
and $x$ lies in the Lie algebra $\mathfrak m(F)$ of $M$. No smoothness,
regularity or finiteness of the orbit is used.

Write $\Gamma=\mathrm{Aut}(K/F)$ and $\bar y\in\mathfrak m(K)$ for the
extension of a vector $y\in\mathfrak m(F)$ (`extend`). A transporter is a
point $g\in M(K)$ with $\mathrm{Ad}(g)\bar x$ fixed by $\Gamma$. Its rational
endpoint $x_g\in\mathfrak m(F)$ (`endpoint`) satisfies
$\overline{x_g}=\mathrm{Ad}(g)\bar x$ (`extend_endpoint`).

## Extension of the rational adjoint action

A rational point $m$ of $M$ is a section, an element of `rationalPoints M`.
Write $\bar m\in M(K)$ for its image under the identification of sections with
$F$-points, `AffineWeil.sectionsCoeffEquiv`, followed by coefficient extension
`GaloisPoint.extend`. The theorem `extend_smul` states

$$
\overline{\mathrm{Ad}(m)y}=\mathrm{Ad}(\bar m)\,\bar y\qquad(y\in\mathfrak m(F)).
$$

It is `adjoint_naturality` for the algebra map $F\to K$, from
[the adjoint action on tangent kernels](../../GroupScheme/Lie/Adjoint.md).

## The orbit criterion

`rationalClass_eq_iff` proves that two transporters $g,h$ have the same
rational class exactly when $\mathrm{Ad}(m)x_h=x_g$ for some rational point
$m$ of $M$. This is the first part of the statement.

By definition in [`StableOrbit`](../StableOrbit.md), the class of $g$ is the
orbit of $\mathrm{Ad}(g)\bar x$ under the subgroup $M(K)^\Gamma$ of
$\Gamma$-fixed points (`fixedGroup`). By `Quotient.eq` the classes of $g$ and
$h$ agree exactly when $\mathrm{Ad}(a)\mathrm{Ad}(h)\bar x=\mathrm{Ad}(g)\bar x$
for some $a\in M(K)^\Gamma$.

The proof first shows, for each rational point $m$, that
$\mathrm{Ad}(m)x_h=x_g$ holds exactly when
$\mathrm{Ad}(\bar m)\mathrm{Ad}(h)\bar x=\mathrm{Ad}(g)\bar x$. After
rewriting with `extend_endpoint` and `extend_smul`, the second equation says
$\overline{\mathrm{Ad}(m)x_h}=\overline{x_g}$. One direction applies
extension. The other is the injectivity of extension of Lie vectors,
`Lie.lieKernelMapLinear_base_injective` from
[Galois descent of Lie vectors](../../GroupScheme/Lie/GaloisFixedDescent.md),
which uses that $M$ is locally of finite type.

- If the classes agree, with witness $a$, then
  `GaloisPoint.mem_range_extend_iff_algebraic` from
  [affine point descent](../../GroupScheme/AlgebraicGaloisPointDescent.md)
  writes $a$ as the extension of an $F$-point $b$. This uses that $M$ is
  affine and $K/F$ is Galois, with no finiteness of degree. The section $m$
  corresponding to $b$ has $\bar m=a$, so $\mathrm{Ad}(m)x_h=x_g$.
- Conversely, for a rational point $m$ with $\mathrm{Ad}(m)x_h=x_g$, the
  point $\bar m$ is $\Gamma$-fixed by `GaloisPoint.conjugate_extend`, and it
  is a witness for the equality of classes.

## Independence of the chosen transporter

Let $A$ and $B$ choose transporters over the classes (`LieClassPoints`), and
let $c$ be a class. Both $A(c)$ and $B(c)$ have class $c$ (`class_repr`).
The orbit criterion with $g=B(c)$ and $h=A(c)$ gives a rational point $m$ with
$\mathrm{Ad}(m)x_{A(c)}=x_{B(c)}$. By `point_eq` the two ambient points are
$di(x_{A(c)})$ and $di(x_{B(c)})$. The equivariance `target_smul`,
$di(\mathrm{Ad}(m)y)=\mathrm{Ad}(i(m))\,di(y)$, then gives
$\mathrm{Ad}(i(m))\,di(x_{A(c)})=di(x_{B(c)})$, which is the second part of
the statement.
