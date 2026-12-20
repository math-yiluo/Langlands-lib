# Removing the second row for even Arthur length

The convention immediately before Theorem 6.5.1 in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, p. 114, omits one
row when $\kappa=1/2$. `MainDiagram.EvenRowStatement` gives a criterion
for doing this with independently presented induced representations and
a specified inclusion.

Let $b=2\beta+1$ be even. Take a realization `R : HNTRealization D S ρ`
of Definition 6.4.1 (p. 109). Its ordered parabolic `R.induced` realizes
the selected standard module `D.std` as
$\mathcal I(\mathfrak m)\rtimes\tau$. Here $\tau_0$ is the tempered
part of the standard module of $\pi_0$. The condition
`OriginalTemperedRow R M` identifies `M.P₂` with
$\mathcal I(\mathfrak m)\rtimes\tau_0$ along the same ordered parabolic.
It uses a representative of the class of $\tau_0$ on the residual group
and equality of the pairs consisting of the group and the class. There
is no compatibility assumption between this realization and `M.into`.

The multiplicity-one hypothesis on `D.std` is an input from the argument
of Lemma 6.4.3 (pp. 112–114). It includes the existence of a finite
composition series. Under these hypotheses the statement gives
$2\kappa=1$, absence of a zero midpoint in $\mathfrak m_{\rm GL}$,
and surjectivity of the selected inclusion `M.into`. Its injectivity
is part of `StarMaps`.

Assume also the image and restricted action of Lemma 6.4.3, expressed
by `M.Specialization`. Then `M.top` acts as the identity on the whole
sorted induction, and `M.vertical` has image the marked copy of $\pi$
in the maximal induction. For every $c\in\mathbb C$ the equality

$$
 M.\mathrm{paired}\circ M.\mathrm{vertical}
 =c\, M.\mathrm{vertical}\circ M.\mathrm{top}
$$

is equivalent to `M.paired` acting by $c$ on that copy. This result
leaves construction of the induced models and evaluation of the
normalizing scalar separate.
