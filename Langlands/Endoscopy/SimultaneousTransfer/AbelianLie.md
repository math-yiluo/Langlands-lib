# The abelian Lie algebra with trivial character

`AbelianLie.realization` constructs the [Lie chart and expansion](LieChart.md)
for a finite-dimensional vector space $V$ over a nonarchimedean local field
with trivial adjoint action and trivial symmetry group. This models the Lie
algebra of a torus, with the trivial twisting character. In this case all
points are regular elliptic and orbital integrals in the chosen coordinates
are point evaluations. All Schwartz–Bruhat tests are cuspidal.

Choose a unitary additive character as in `UnitaryAdditiveCharacter`, a
nonsingular symmetric bilinear form $B$ and an additive Haar measure $\mu$.
Use the module topology, Borel measurable space, continuous scalar action
and zero-dimensional topology in the construction. The orbital quotient
is linearly equivalent to the test space since point evaluations separate
tests. `action` transports the actual Fourier transform along this equivalence.
The chart uses the neighborhood filter at zero, with dilation by $s$ on
tests acting by evaluation at $s^{-1}x$ on the indices.

One linear form suffices for the expansion. Local constancy implies that
vanishing at zero gives a zero germ. Evaluation at zero after Fourier
transformation is integration against the constant density $1$, because
$B(0,x)=0$. Continuity and compact support give the required integrability.

As a consequence `AbelianLie.approximate` realizes the neighborhood case
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. I, I.4.1, pp. 74–75, (2), for this abelian model. For every
Schwartz–Bruhat test $f$ and every neighborhood $U$ of zero there is a
Schwartz–Bruhat test $g$ supported in $U$ with $\widehat g=f$ on some
neighborhood of zero. The proof applies the [finite detection argument](GermExpansion.md)
to the germ of $f$ and reads the resulting equality of germs as eventual
pointwise equality. This concerns the Lie algebra. Passing from a group
to such a chart requires a descent map.
