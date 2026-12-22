# Twisted compact tests in simultaneous signed coordinates

`SignedFiltrationStatement` specializes `ExponentialFiltrationStatement`
to the signed inverse transpose twist on $G=\mathrm{GL}_{n+1}(E)$. Use
the normed, topological and measure hypotheses of the Lean statement.
The extension $E/F$ is finite over a characteristic zero ultrametric local
field, with an involutive $F$-automorphism. Let $S$ be the signed adjoint,
$\theta$ the group twist, $A$ the opposite unit shift and $P_+$ strict
upper projection. Let $\iota:H\to G$ embed $H$ topologically as the fixed
group. Fix a unitary additive character $\psi$ of $F$.

Suppose a continuous linear equivalence $i:(X\times Y)\times T\to M_{n+1}(E)$
identifies $-S$ with $(m,v)\mapsto(-m,v)$ and $P_+$ with
$((x,y),v)\mapsto((x,0),qv)$ for a continuous linear map $q$. Suppose
$i(0,z)=A$ and $\dim_F X\le\dim_F Y$. Write $m=|2|_F$ for the scalar Haar
modulus, $\delta=m^{\dim_F(X\times Y)}$ and $\ell=\dim_F Y-\dim_F X$.

There is a clopen conjugation-invariant identity neighborhood $V$ in $H$.
There is an open partial homeomorphism $f:T\dashrightarrow H$ taking zero
to one with target inside $V$, realizing $\exp(i(0,v))$ through $\iota$
on its source. On $T$ the field trace of matrix product trace induces a
symmetric nondegenerate pairing $\beta$, and $[A,-]$ induces an endomorphism
$d$. For some compact open additive subgroup $Z\subset T$ and every
$a\in F^\times$,
$$
dv\in aZ^\perp\quad\Longleftrightarrow\quad v\in aZ+\ker d,
$$
where the annihilator uses $\psi$ and $\beta$. There is an $s\in F^\times$
with $\|s\|<1$ and $t_j=s^j\to0$.

For two-sided Haar measures $\mu,\nu$ on $G,H$ and additive Haar measure
$dT$ on $T$, there are a positive rescaling $c\nu$ still two-sided Haar,
a twisted pushforward $P$ on $V$ with fiber denominator $\delta$, and a
Schwartz–Bruhat test $u$ of $\mu$-integral one. Eventually
$(c\nu)(f(t_j Z))=dT(t_j Z)$ in real measure values.

For any action of $H$ on $T$ and finite character germ $\Gamma$, assume
square homogeneity in the indicated dimensions and exclusion of $z$ from
the supports of all lower terms and of all regular terms except the chosen
$r_0$. Require `OrbitPatch` for this term in the neighborhoods
$z+t_jZ^\perp$ at radii `dilationRadius` of $t_j$. Then there is a stable
sequence of compact types approximating the upper unitriangular subgroup
with standard character from $\psi\circ\mathrm{Tr}_{E/F}$. The types are
eventually $\theta$-invariant. Under `tensorLift` for $f,P,u$ and Fourier
transform for $\psi,\beta,dT$, they isolate $r_0$ with positive factor
$\sqrt{m^\ell}/\sqrt\delta$ in the sense of `IsolatesCompact`.

The specialization uses `SignedBracketsStatement` for the pairings,
`SignedTraceStatement` and `InvolutionPushStatement` for the normalized
push, and `SignedDirectionsStatement`, `SignedContractionStatement` and
`SignedShiftStatement` for the torus, the directions and their character.
The orbit and germ hypotheses remain separate inputs.
