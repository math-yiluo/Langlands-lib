# Spherical residues with a fixed archimedean factor

This module states two intermediate assertions for the rank of the exceptional
Whittaker coefficient over a totally imaginary number field $K$. It proves neither
assertion. Both use the adelic Kazhdan–Patterson cover of $\mathrm{GL}_{r+1}$ of
degree $n>0$ with a primitive $n$th root in $K$, parameter $c$, faithful kernel
character $\varepsilon$, Steinberg pushout and level data, and rational lift from
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`. The hypotheses on local
cover topologies are the topological group property, local homeomorphism of the
projection and openness of the lifted level almost everywhere. Compactness of
the additive adelic quotient is included explicitly.

The two `Properties` predicates take the rational splitting as a parameter. They
use an exceptional Eisenstein character $\omega$ with exponent $l$, root power
Hecke characters and their completed $L$-functions, an Eisenstein family agreeing
with the defining series on the dominant region for flat sections and meromorphic
pointwise on $U$, and its exceptional residue $\theta$ in the sense of
`IsKPExceptionalResidue`. In each case assume local Whittaker dimension one at
every finite place with $|n|_v=1$. Let $S$ be any finite set of finite places
containing all finite places with $|n|_v\ne 1$. Write $F$ for the space of
archimedean compact-finite Eisenstein sections, $V$ for the complex span of
$\theta(F)$ and $L$ for the lifted level away from $S$. Sphericity below means
right invariance under $L$.

`HasKPInfiniteFactor D a f` means that there exists a function $b$ on the finite
cover such that
$$ f(gz)=b(g)a(z) $$
for every $g$ projecting to the identity at infinity and every $z$ projecting to
the identity at all finite places. Both subgroups contain the central kernel.
The equality is required for every such pair, with no choice of splitting.

## Replacement at infinity

`KPThetaWhittakerInfiniteFactorStatement` asserts that for each continuous
nontrivial additive character of the adeles trivial on $K$, there exists one
function $a$ on the cover with the following property. For every spherical
$\varphi\in V$ and every $e$ projecting to the identity at $S$ and into the
linear level at all other finite places, there is a spherical $f\in F$ with
infinite factor $a$ satisfying
$$ W_\psi(\varphi)(he)=W_\psi(\theta f)(h) $$
for every $h$ in the finite cover. Here $W_\psi$ is `borelWhittakerCoefficient`
with the specified unipotent lifts. There is no restriction on the infinite
coordinates of $e$. The section may depend on $\varphi$ and $e$, but must work
for all $h$ simultaneously.

## The image for one factor

`KPThetaFixedInfiniteFactorImageStatement` asserts that for each family $R$ of
local exceptional realizations at $S$ and each function $a$ there is one complex
linear map $T$ from `KPRealizationTensorSpace R` to functions on the cover. Its
image lies in $V$, it intertwines each local action with adelic right translation,
and its image contains $\theta f$ for **every** spherical $f\in F$ with infinite
factor $a$. The zero map is allowed when all such residues vanish.

## Origin and use

These are internal formulations motivated by D. A. Kazhdan and S. J. Patterson,
*Metaplectic forms* (1984), §II.2. Theorem II.2.1 and the discussion on p. 118
relate the residue to a restricted tensor product. The separation of the
archimedean Jacquet integrals on pp. 121–122 motivates replacement at infinity.
The factorization in the proof of Theorem II.2.5(b), p. 126, motivates using a
single copy of the tensor at $S$. The two assertions express these ideas for
compact-finite sections using equality of functions and inclusion of images.
They are intermediate goals devised for this argument. Together they would put
the finite restrictions of all the indicated translated coefficients in the
image of $y\mapsto W_\psi(Ty)|_{\mathrm{finite}}$, where one can use irreducibility
and scalar endomorphisms to compare intertwining maps.
