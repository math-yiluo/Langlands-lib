# Relative invariance of the square root density

The density on the Lie algebra in Arthur, *The local behaviour of weighted
orbital integrals*, §5, p. 246, is a square root of an absolute polynomial
value on an open domain. `RaoCovarianceStatement` states a sufficient
matrix criterion for its use in [compact averaging](RaoOrbit.md) and
hence in the shift calculation of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, II.1.5, pp. 194–195. This file
states the criterion without a proof. The matrix hypotheses are additional
geometric inputs. Arthur's description of the measure alone does not
supply them.

## Transformation of the polynomial

Let $M$ be a locally compact topological group, $Y$ a topological twisted
space with its Borel measurable space and $Q$ a closed subgroup of $M$.
Let $F$ be a nonarchimedean local field, $dx$ an additive Haar measure on
$F^\alpha$ for a finite index set $\alpha$, $O$ open, $P$ a polynomial
nonzero somewhere on $O$, and $\xi:F^\alpha\to Y$ measurable.

`RaoLinearAction` asks for square matrices $b(x)$ of fixed finite size
with determinant $P(x)$ on $O$. For each $q\in Q$ there are a linear
automorphism $T$ of $F^\alpha$ preserving $O$ in both directions and a
square matrix $W$ of the same size as $b(x)$ such that on $O$
$$
 \xi(Tx)=q^{-1}\xi(x)q,\qquad W^t b(Tx) W=b(x).
$$
The last requirement is
$$
 \Delta_Q(q) |\det T|_F=|\det W|_F,
$$
with the residue-normalized absolute value. The intended interpretation
of $b(x)$ is the matrix of a varying bilinear form, with $W$ acting on
its arguments. The identity is the ordinary change of basis law. It
allows the determinant of the form to contribute a square to the
transformation factor, including the empty matrix case.

## Transformation of the measure

Let $d(x)=1_O(x)\sqrt{|P(x)|_F}$ and $\nu=d(x)\,dx$ as in
[the density formula](RaoDensity.md). The statement gives sigma
finiteness, finiteness on compact sets, nonvanishing, concentration on
$O$ and `OrbitCovariance` for $\xi_*\nu$.

Indeed the determinant identity gives $d(x)=|\det W|_F d(Tx)$.
The [linear Haar change of variables](../../HarmonicAnalysis/LinearHaarScaling.md)
contributes $|\det T|_F^{-1}$ to the pushforward, by the
[comparison of absolute values](../../HarmonicAnalysis/HaarAbsoluteValueComparison.md).
The ratio is exactly $\Delta_Q(q)$ for the direction of conjugation
specified above. Local boundedness and positivity on a nonempty open
subset follow by continuity of the polynomial and the absolute value.
