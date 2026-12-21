# Stable separation by common regular Levi points

`Langlands.Endoscopy.SimultaneousTransfer.stableSeparation` proves
[`StableSeparationStatement`](StableRestriction.md). Let $F$ be a
nonarchimedean local field of characteristic zero. In the
[auxiliary Levi diagram](AuxiliaryLevi.md), write $N$ for the upstairs
Levi with twist $\psi$, $J$ for its ambient group, $j$ for the twisted
inclusion, and $C\xrightarrow{i}N\xrightarrow{\pi}M$ for the central
extension. Use the [stable orbital forms](Stable.md) with convergence,
coherence and `Stable.CentralMeasures` as in the statement.

Suppose $g$ is a Levi test and $S(p,g)=0$ whenever $p$ is strongly
regular in the upstairs Levi and $j(p)$ is strongly regular in the
ambient space. For each strongly regular $p$ in the Levi we find a
central $z\in N(F)$ such that $zp$ is common regular and
$S(zp,g)=S(p,g)$. This gives vanishing at every Levi index, hence
membership in the intersection of the kernels defining the stable quotient.

## One translation for the whole test

The projected support condition gives a compact $K\subset M(F)$ containing
$\pi(x)$ whenever $g(x)\ne 0$. For each $y\in K$ choose a lift $x$.
Local constancy gives $g(at)=g(t)$ near $(1,x)$ in $N(F)\times N(F)$.
The open map $1_{N(F)}\times\pi$ sends this neighbourhood to a
neighbourhood of $(1,y)$. For a pair $(a,\pi(t))$ in this image the
equality holds for every lift of $\pi(t)$. Indeed, any other lift has
the form $i(c)t$, and centrality and equivariance give

$$
g(a i(c)t)=\chi(c)^{-1}g(at)=\chi(c)^{-1}g(t)=g(i(c)t).
$$

Compactness of $K$ now gives an identity neighbourhood on which the
equality holds simultaneously for every $t$ above $K$. Impose the same
condition on $a^{-1}$. If $g(t)=0$ and $g(at)\ne 0$, applying the
inverse translation at $at$ gives a contradiction. Thus `smallTranslations`
produces $g(at)=g(t)$ for all $t$ and all $a$ in one identity neighbourhood.

For fixed $p$, `regularShift` uses `LeviPerturbation.genericRegular` from
[LeviSeparation](LeviSeparation.md). It gives a central cocharacter
$\lambda$ of $N$ such that $j(\lambda(t)p)$ is strongly regular outside
a finite set of parameters $t\in\mathbb G_m(F)$. The parameter group is
uncountable by `uncountableParameters` in the same module.
`chooseParameter` adapts the countability argument there to an arbitrary
identity neighbourhood $V$. Lift a countable dense sequence in the image
of $\lambda$ to parameters $d_n$. For each $t$ some $n$ satisfies
$\lambda(d_n^{-1}t)\in V$. If all parameters mapping into $V$ lay in the
finite exceptional set, its countably many translates by the $d_n$ would
cover the parameter group. Taking $V$ from `smallTranslations` thus gives
the required $z=\lambda(t)$ preserving $g$.

## Translation of the rational classes

Let $r^x=x^{-1}r\psi(x)$. Scheme-theoretic centrality gives
$(zr)^x=zr^x$ over $F$ and over its algebraic closure. For the latter,
`geometricMul` pulls the central section back to the algebraic closure
and transports commutation through `baseChangeBasePointsEquiv`. Also
$\operatorname{Int}(zr)\psi=\operatorname{Int}(r)\psi$, so the same
regular model works for both points by
[`RegularModel.ofAdjointAt`](LeviSeparationReduction.md). This gives the
embedding `shift` on regular points.

If $R$ is the chosen transversal of the rational classes in the geometric
class of $p$, `shiftReps` uses its image $zR$ at $zp$. Geometric
conjugacy gives membership in the new class. For coverage, multiply a
point of this class by $z^{-1}$, use coverage by $R$ and translate back.
Uniqueness follows by cancelling $z$ in a rational conjugacy between two
translated representatives.

## Equality of each normalized integral

The discriminant in the stable test is computed downstairs. The equality
of twisted adjoints at $zr$ and $r$ descends by
[`Auxiliary.adjointAt_hom_comp_π`](AuxiliaryProjectionBasic.md), since
$\pi$ is flat and surjective and hence an epimorphism of schemes
(`projectedAdjoint`). Consequently the projected adjoint differentials
and their square-root discriminants agree.

Write $H_r$ for the neutral centralizer subgroup of $M(F)$ used at $r$.
`Stable.CentralMeasures` identifies $H_r$ with $H_{zr}$ by the identity
on elements and preserves their Haar measures. Applying
[`conjugateMeasure`](../../Analysis/Local/QuotientConjugateProof.md) with
conjugator $1$ gives a measure-preserving homeomorphism
$H_r y\mapsto H_{zr}y$ between the measured left quotients. Lift $y$ to
$x\in N(F)$. The pulled-back integrand is $g((zr)^x)=g(zr^x)=g(r^x)$.
Changing variables and using the discriminant equality proves
$I(zr,g)=I(r,g)$ in `normalizedShift`. Equality here preserves the
relative weights of all summands.

Finally `orbitalShift` applies [stable covariance](StableCovariance.md)
at the point $zp$ with auxiliary torus element $1$. Coherence makes the
sum over the chosen representatives at $zp$ equal to the sum over $zR$.
Reindexing the latter and applying `normalizedShift` gives

$$
S(zp,g)=\sum_{r\in R} I(zr,g)=\sum_{r\in R} I(r,g)=S(p,g).
$$

Only $zp$ needs ambient regularity for the vanishing hypothesis. The
comparison of the sums takes place entirely in the Levi.
