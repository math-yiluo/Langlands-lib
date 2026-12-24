# Positivity from extremal lines

`OrdinaryPositivityStatement` gives a criterion for the positivity
hypothesis in [RelativeIwasawa](RelativeIwasawa.md) and the height data
in [RaoHeights](RaoHeights.md). It uses the extremal vector method of
Arthur, *The local behaviour of weighted orbital integrals*, §3,
pp. 236–239, for the modified weights of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–195. The separation condition and this sufficient criterion are
derived here. This file states the result without proof.

## Evaluating a weight

Let \(P\) be a chamber for an [Iwasawa family](CentralProjection/IwasawaVertices.md)
on \(D\) with compact open \(K\), and write \(H_P\) for `ordinaryHeight`
with projection \(\pi\). An `IwasawaLine` is given by a representation
\(\rho\) on a finite coordinate space over the local field, a generator
\(u\) and a real linear weight \(\mu\). The orbit \(\rho(K)u\) has constant
sup norm one. The action of the parabolic on \(u\) is by a rational
character \(\chi\) of its Levi, with \(\mu(\pi h)=h(\chi)\) for every
real additive functional on the rational characters.

For each \(s>0\) satisfying \(|z|_F=\lVert z\rVert^s\) for the
residue-normalized absolute value and `LocalGalois.localNormedField`,
the first assertion is
\[
 \exp(-\mu(H_P(g))/s)=\lVert\rho(g^{-1})u\rVert.
\]
Indeed, for \(g=p k\) the inverse acts first by the inverse character
and then by \(k^{-1}\). Only the compact orbit of this generator enters
the norm calculation.

## Comparing adjacent chambers

For each pair \(P,Q\) adjacent along \(v\), `SeparatingLines` assumes a
line for \(P\) with \(\mu(v)>0\). One coordinate of its generator has
norm one and is unchanged by the kernel of the Levi projection at \(Q\).
Together with \(\mu\), the weights vanishing on \(v\) and realized by
common lines for \(P,Q\) separate the height space. Existence of these
representations and coordinates for a given group is a hypothesis.

The second assertion gives positivity of the family \((-H_P(g))_P\).
To see the sign, remove the Levi and compact factors in the decomposition
at \(Q\). At the remaining kernel element the distinguished coordinate
bounds the norm from below by one. Hence \(\mu(H_Q(g)-H_P(g))\geq 0\).
The common lines give equality of the corresponding weights of the two
heights. Separation identifies the difference with
\(\mu(H_Q(g)-H_P(g))v/\mu(v)\).

Finally, a chart whose compact subgroup lies in \(K\), whose Levi maps
into the given Levi and whose radical lies in the projection kernel at a
reference chamber satisfies `IwasawaHeights` there. Right invariance gives
local constancy since \(K\) is open. The left translation and vanishing
on the radical come from the parabolic projection.
