# Folded coroots from lifted reflections

`DiagramReflectionLift` gives, for each root of the connected
centralizer, an automorphism of the original root datum inducing the
corresponding reflection on the fixed cocharacter lattice. This is
an input to `DiagramParabolicCover.ofReflections`. The constructor
derives the folding identities used in the comparison of tori in
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3,
pp. 150–151. See [DiagramFolding](DiagramFolding.md) for the coroot
conventions. The hypotheses include preservation of the original base
by the twist and the signed centralizer root test.

Write $\rho$ for an indivisible restriction represented by $\alpha$
and $v$ for the orbit sum of its coroot. The fixed lattice embedding
$g$ contains $v$ in its image. For $g(y)=v$, the value $\rho(y)$ is
the sum $c$ of the Cartan column of $\alpha$ over the restriction
fibre. `norm_value` proves this by evaluating the orbit character on
the fixed lattice and cancelling the orbit length. If $2\rho$ occurs,
`double_column` gives $c=1$. Otherwise each off-diagonal entry on
the fibre must vanish. Indeed the only other possible value is
$-1$, and reflecting the corresponding root in $\alpha$ would give
a root restricting to $2\rho$. Thus `column_two` gives $c=2$.

If the centralizer root is $j=n\rho$ for $n=1$ or $2$, the reflection
negates $\rho$. By `restrict`, the lifted action on indices followed
by taking opposites permutes the fibre of $\rho$. Summing coroots
gives `neg_norm`, which says the lift sends $v$ to $-v$. Applying the
cocharacter reflection formula to $y$ now gives
$$
  n c\, g(j^\vee)=2v.
$$
For $n=1$ the folded coroot therefore maps to $2v$ when the double
occurs and $v$ otherwise. For $n=2$ the centralizer root test ensures
the double occurs, so the image is $v$. The equality of periods for
two lifts of the same restriction follows from `DiagramAmbient.period_eq`.
Together these supply all three fields of `DiagramFolding`.
