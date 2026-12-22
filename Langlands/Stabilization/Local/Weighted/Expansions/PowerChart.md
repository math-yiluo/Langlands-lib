# Clearing rational root denominators near the identity

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.3–4, pp. 282–284, the scaled roots of II.1.8–9 give logarithmic
products evaluated using the exponential. `PowerChartStatement` is a change
of variables for this description. It relates the rational evaluation on
p. 282 to the integral characters used for II.3.1, pp. 276–277.

Choose coordinates on the split component and a positive common denominator
$N$. Write $P(t)=t^N$ on $(F^\times)^I$. Over a non-archimedean local field
of characteristic zero, for each $m\in\mathbb Z^I$ we have near one
$$\exp\langle m/N,\log P(t)\rangle=\prod_i t_i^{m_i}.$$
The statement allows a different neighbourhood for each $m$. Finitely many
characters can be treated on the intersection of these neighbourhoods.

The image under $P$ of the neighbourhood filter at one is itself, and so is
the image of `atOne`, which also allows local Haar-null exceptions. Pullback
induces a complex linear automorphism of the latter germs. No equality of
Haar measures is asserted. The coordinate radius, defined as the sum of the
residue-normalized absolute values of $t_i-1$, is multiplied near one by
$|N|_F$. This factor can differ from one.

For every radius $d$ and finite set $S$ of integral wall characters,
`Equivalent S d f g` holds precisely when the two pullbacks are equivalent
with radius $d\circ P$ for the same $S$. Here `Equivalent` uses the
power-saving estimates on the domains with lower bounds
$|\alpha(t)-1|_F>c\,d(t)$ for all $\alpha\in S$ and every fixed $c>0$.
This last assertion concerns actual representatives.
