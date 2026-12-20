# Rational and adelic classes in a geometric conjugacy class

## Indices for elliptic terms

R. E. Kottwitz, *Stable trace formula: elliptic singular terms* (1986),
§6.1 and §9.6, pp. 381 and 394–395, uses two indices inside the geometric
class of the image of a semisimple element under an inner twist. The inner
sum in (9.6.1) runs over rational conjugacy classes. The middle sum in
(9.6.5) runs over adelic conjugacy classes. The map between them can
have empty fibres, and a nonempty fibre can contain several rational
classes.

Fix a number field $F$ with algebraic closure $\bar F$ and a group scheme
$G$ over $F$. Write $\mathbb A$ for the full adele ring of $F$
and take $\overline{\mathbb A}=\mathbb A\otimes_F\bar F$ as the geometric
coefficient algebra. The following definitions in
`Langlands.Stabilization.Elliptic` work for any conjugacy class
$z\in\operatorname{ConjClasses}(G(\bar F))$.

* `SectionPoints` models $G(F)$ by sections over the base. `extendSection`
  pulls a section back to the spectrum of an $F$-algebra.
* `RationalClasses F G z` is the fibre over $z$ of extension from $F$ to
  $\bar F$ on conjugacy classes. `rationalClass` takes a section and a
  proof of its geometric class to an element of this fibre.
* `AdelicClasses F G z` consists of the conjugacy classes in $G(\mathbb A)$
  whose extension by `fromAdeles` agrees with `fromClosure` applied to $z$.
  Both maps use the canonical inclusions into `GeometricAdeles`.
* `localize` applies the diagonal map to a rational class. Its image lies
  in the specified adelic fibre since both ways of pulling a section back
  to $\operatorname{Spec}(\overline{\mathbb A})$ agree over the base.

These indices use quotient types throughout. No choice of representatives,
existence of a rational lift, or finiteness of the class sets enters their
definition.

## Fibre statement

`AdelicFibreStatement` formulates the comparison behind (9.6.2). Assume
$G$ is separated and quasi-compact over $F$. Let $x\in G(F)$ lie over
$z$ and let $i:I\to G$ represent the full centralizer of $x$, with $I$
smooth and geometrically connected over $F$. The statement asserts the
existence of an equivalence

$$
 \{c\in\mathrm{RationalClasses}(z)\mid
       \mathrm{localize}(c)=\mathrm{localize}([x])\}
 \simeq \ker[\ker^1(F,I)\longrightarrow\ker^1(F,G)].
$$

The kernel on the right is the inverse image of the distinguished point,
`Langlands.GroupScheme.NumberFieldHasseKernel.Relative`. The statement
uses no group law on this kernel. Taking cardinalities for a finite
kernel gives the count in (9.6.2).

This is a derived form of the count. Its proof reduces to identifying the
left side with `Langlands.GroupScheme.AdelicallyConjugateClasses x` by
passing from a fibre of conjugacy classes to the quotient of sections
satisfying both conjugacy conditions. The equivalence
`Langlands.GroupScheme.adelicallyConjugateClassesEquivRelativeHasseKernel`
then applies. These are the geometric hypotheses of that equivalence.
Ellipticity and the further cohomological assumptions of §9.6 enter other
steps such as the dual description in (9.6.3). This module states the
fibre comparison and defines its indices.
