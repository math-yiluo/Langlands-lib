# Compact tests from nilpotent quotient formulas for the signed twist

`SignedTestsStatement` combines triangular splitting, the twisted filtration
and the geometry of nilpotent orbits. Use the normed field, space and group
hypotheses in the declaration. In particular $E/F$ is a finite extension
of ultrametric local fields of characteristic zero, $\sigma$ is an involutive
$F$-automorphism, and $\psi$ is a unitary additive character of $F$.
Write $G=\mathrm{GL}_{n+1}(E)$ and $\theta$ for the signed inverse transpose
with coefficient action by $\sigma$. The embedding $\iota$ identifies $H$
with the fixed group of $\theta$. The linear embedding $i$ identifies $T$
with the skew subspace for the signed adjoint, equivariantly for the given
$H$-action and conjugation. It takes $z$ to the opposite unit shift.

Let $X,Y$ be the moving strictly upper and moving lower triangular spaces
of `SignedSplittingStatement`, respectively. With $m$ the Haar modulus of
multiplication by $2$ on $F$, set
$$
\delta=m^{\dim_F(X\times Y)},\qquad
\tau=m^{\dim_F Y-\dim_F X},\qquad r=\sqrt{\tau}/\sqrt{\delta}.
$$
The exponent of $\tau$ uses natural subtraction. Both moduli are positive.
The twist and action on $T$ are continuous, and the action commutes with
$F$-scalars.

Fix two-sided Haar measures $\mu,\nu$ on $G,H$ and additive Haar measure
$dT$ on $T$. There are a clopen invariant identity neighborhood $V$ in $H$
and an exponential chart $f$ from a neighborhood of zero in $T$ into $V$,
with $f(0)=1$ and $\iota(f(v))=\exp(i(v))$ on the source. The field trace
of matrix product trace gives a symmetric nondegenerate pairing $\beta$
on $T$. There are a sequence $t_j\in F^\times$ tending to zero, a positive
rescaling $c\nu$ still two-sided Haar, a twisted push $P$ for $\mu,c\nu$
with `TwistedFibers` of denominator $\delta$, and a test $u$ of
$\mu$-integral one. Write $R$ for Fourier transform with $\psi,\beta,dT$
and $S$ for `tensorLift` using $f,P,u$.

Suppose a germ $\Gamma$ with finite regular family satisfies `SignedGermData`
for $c\nu,i,z,r_0$. This requires quotient orbital formulas, nilpotent
representatives of the stated commutator ranks, distinct regular orbits
and the representative $z$ at $r_0$. For some $b>0$, `normalizeSignedTerm`
multiplies the distribution at $r_0$ by $b$ and divides its coefficient by
$b$, leaving every other term unchanged. The new germ $A$ satisfies the
same geometric conditions. For every distribution on $G$ the `TwistedGerm`
expansion with $R,S$ is equivalent for $A$ and $\Gamma$.

The terms of $A$ are square homogeneous in their specified dimensions.
The regular ones composed with $R$ are linearly independent. There is a
stable sequence of compact types approximating the upper unitriangular
group and the standard character for $\psi\circ\mathrm{Tr}_{E/F}$,
eventually invariant under $\theta$, isolating $r_0$ for $A,R,S$ with
positive factor $r$ in the sense of `IsolatesCompact`.

This is a geometric criterion for the tests in `TwistedNormStatement`.
The lattice of `SignedFiltrationStatement` and the local section of
`SignedOrbitSectionStatement` allow the quotient measure at $z$ to be
normalized using the small exponential subgroups and their stabilizers.
The existence of a character expansion and the quotient formulas for its
terms are separate analytic inputs.
