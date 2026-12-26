# A common nilpotent fiber for signed twisted expansions

`SignedFamilyStatement` fixes the orbital distributions before choosing a
representation. Use the normed field and topology hypotheses of
`SignedTestsStatement`. Thus $E/F$ is a finite extension of ultrametric
local fields of characteristic zero and $\sigma$ an involutive
$F$-automorphism of $E$. On $G=\mathrm{GL}_{n+1}(E)$ let $\theta$ be the
signed inverse transpose with coefficient action by $\sigma$. The embedding
$\iota$ identifies $H$ with its full fixed group. The linear embedding $i$
identifies $T$ with the signed skew space, carries the continuous action to
conjugation, and takes $z$ to the opposite unit shift. Write $N$ for the
nilpotent cone in $T$.

Fix two-sided Haar measures $\mu,\nu$ on $G,H$, additive Haar measure $dT$
and a unitary additive character $\psi$ of $F$. For $X,Y$ the signed moving
upper and lower spaces, let $m$ be the modulus of multiplication by $2$ on
$F$, $\delta=m^{\dim_F(X\times Y)}$, $\tau=m^{\dim_F Y-\dim_F X}$ with
natural subtraction and $r=\sqrt{\tau}/\sqrt{\delta}$. The twist is
continuous, scalar and group actions commute, and $\delta,\tau,r$ are positive.
There are a clopen conjugation invariant neighborhood $V$ of $1$, an
exponential chart $f$ at $0$ with target in $V$, a symmetric nondegenerate
signed trace pairing $\beta$, a null sequence of nonzero field elements and
a positive rescaling $c\nu$ still two-sided Haar. A twisted push $P$ for
$\mu,c\nu$ satisfies `TwistedFibers` with denominator $\delta$. Write $R$
for Fourier transform with $\psi,\beta,dT$. A test $u$ of $\mu$-integral one
fixes the lift $S$ given by `tensorLift` with $f,P,u$.

There are finitely many continuous invariant coordinates $\xi$ with
$\xi^{-1}(\xi(0))=N$, a germ $\Gamma$ with a finite regular index set and
distinguished index $r_0$, and a stable sequence of compact types $B$
approximating the upper unitriangular group and the standard character
for $\psi\circ\mathrm{Tr}_{E/F}$. The types are eventually $\theta$-invariant.
For every positive rescaling of the regular terms fixing the scale at $r_0$,
the resulting germ $A$ satisfies `SignedGermData` for $c\nu,i,z,r_0$ and
`CharacterGerm.InvariantFiber` for $H,\xi$. Its regular terms composed with
$R$ are linearly independent. The tests $B$ isolate $r_0$ with factor $r$
for $R,S$. For each irreducible admissible representation with twisted
extension there exist regular and lower coefficients giving a `TwistedGerm`
expansion of its twisted trace with these distributions. The coefficients
work for every lift with $u$ replaced by a test of integral one. They may
depend on the extension and on the rescaling.

This formulation combines `SignedNilConvergenceStatement`, `SignedFiniteStatement`
and `SignedConeStatement` with the normalization in `SignedTestsStatement`.
Positive rescaling is absorbed by inverse rescaling of stabilizer Haar
measures and preserves support and invariance. This keeps the full fiber for
orbital comparison while `SignedNilContractionStatement` and
`SignedShellStatement` give expansions in each normalization. The statement
does not identify transfer factors or construct a parameter packet.
