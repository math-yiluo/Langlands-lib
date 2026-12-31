# Transport of twisted inducing series

`ChartMove.transport` gives the trace comparison used in `finiteCharts`.
Write $i_C$ for the Levi inclusion on points, $z_C$ for the origin and
$j_C(m)=i_C(m)z_C$ for the twisted inclusion. Write $H_C$ for the twisted
height in the lattice coordinates of $C$. Use analogous notation for $D$.

A `ChartMove C D` records a Levi isomorphism $e:M_D\to M_C$ over the field,
an ambient point $g$ and a point $b\in M_C(F)$. On rational points,
$$
i_C(e(m))=g i_D(m)g^{-1},\qquad g U_D g^{-1}=U_C,\qquad
j_C(b)=g z_D\alpha(g)^{-1}.
$$
The last field is the scheme identity
$e\circ\alpha_D=\operatorname{Int}(b)\circ\alpha_C\circ e$.
These conditions isolate the data needed to transfer a series from $C$ to $D$.

## The inducing pair and parameter map

Pull the ordinary representation $\pi$ back along $e$ and replace the twisted
operator $A$ by $\pi(b)A$. Both Levi characters are restrictions of the
ambient character $\omega$, so they agree along $e$. The twist identity
then gives the required intertwining equation. The original invariant
inner product works for the new pair. Admissibility and irreducibility
pass through the topological group isomorphism, and irreducibility gives
finite length. To check temperedness, pull each irreducible subquotient
back along $e^{-1}$, apply the given temperedness there, then use transport
of temperedness modulo the center and independence of the Haar normalization.

Restriction along $e$ sends fixed rational characters of $M_C$ to fixed
characters of $M_D$ because characters are invariant under inner automorphisms.
Evaluation on these restrictions induces the lattice map
$p:\Lambda_D\to\Lambda_C$ with $p(H_D(m))=H_C(e(m))$. The full lattice
of $D$ gives its dual parameter map $r$ by `existsUnique_dualProjection`.

## Comparison of the traces

Conjugation by $g$ intertwines the actions on the two radicals at $m$ and
$e(m)b$, since $j_C(e(m)b)=g j_D(m)\alpha(g)^{-1}$. Push the Haar measure
on $U_D$ to $U_C$. Uniqueness of Haar scaling and positivity give
$\operatorname{root}_D(m)=\operatorname{root}_C(e(m)b)$.
Taking the ratio with the value at $1$ and applying `StageNormalization.root_mul`
removes $b$. Together with duality for the phases this identifies the
normalized inducing factors at $r(s)$ and $s$.

Use `twistedInduction` to form a single series on $D$ from the transported
pair. At each $s$, the map $f(x)\mapsto f(gx)$ identifies the spaces of
sections and intertwines right translation. Composing with the section
identifications of the two series gives an equivalence on the spaces at zero.
To compare the twisted operators, evaluate at $j_D(1)\alpha(x)$, which
ranges over the whole group. Its translate is $j_C(b)\alpha(gx)$.
The root factors agree, $\pi(b)$ is already part of the new operator,
and the remaining factor is $\omega(g)\,\operatorname{phase}(H_C(b),s)$.
Equivalence invariance and linearity of the twisted distribution therefore give
$$
\operatorname{tr}_C(s)=\omega(g)\,\operatorname{phase}(H_C(b),s)\,
\operatorname{tr}_D(r(s)).
$$
This witnesses `Pullback` with zero parameter translation.
