# Outer automorphisms in a central extension

James Arthur, *A stable trace formula II. Global descent formulas*, §2,
pp. 20–21, uses an isomorphism of outer automorphism groups in the last
step of (2.2). `OuterExtension` records sufficient conditions on the
groups **before** taking outer quotients. It is formulated for two matrix
endoscopic data $D,E$ and allows different Weil groups and cocycles.

Write $A_D$ for the automorphisms of $D$ and $H_D$ for its endoscopic
dual group. An injective homomorphism $f:A_D\to A_E$ must send $H_D$
into $H_E$. The two product hypotheses are

* each element of $H_E$ is a product of an element of $f(H_D)$ with
  an element central in $A_E$,
* each element of $A_E$ is a product of an element of $f(A_D)$ with
  an element of $H_E$.

These hypotheses separate the group calculation from the construction
of a map of endoscopic data for a given $z$-extension. They express
central enlargement of the dual group and generation of automorphisms
upstairs. The module does not assert their existence for a given pair.

The Library's `outKernel` consists of automorphisms acting on the
endoscopic dual group by inner conjugation. `inner_map_iff` proves that
$f(x)$ lies in this kernel exactly when $x$ does. An inner conjugator
upstairs can be replaced by one in $f(H_D)$ by discarding its central
factor. Restrict to $f(H_D)$ and use injectivity. Conversely, equality
of conjugations on $f(H_D)$ extends to the products with central elements.
The second product hypothesis gives surjectivity onto the new outer
quotient because $H_E$ acts by inner conjugation. The first isomorphism
theorem now gives `OuterExtension.equiv` on the actual groups `D.Out`
and `E.Out`, hence equality of their orders.
