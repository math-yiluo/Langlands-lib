# Semilocal Whittaker rank one on compact-finite sections

`kpThetaSemilocalWhittakerRankOneKFinite` proves
`KPThetaSemilocalWhittakerRankOneKFiniteStatement`. That statement is the rank-one
assertion in the proof of Theorem II.2.5 (b) of Kazhdan and Patterson,
*Metaplectic forms*, §II.2, p. 126, for the exceptional residue $\theta$ on
Eisenstein sections that are finite under the preimage of the archimedean standard
compact subgroup. Let $S$ be a finite set of finite places containing the places
dividing $n$. Then one linear form $L$ on the tensor product
$\bigotimes_{v \in S} V(R_v)$ has the following property: for every intertwiner
$T$ from that tensor product into $V_\theta$ and every adelic point $e$ with
trivial coordinates at $S$, the Whittaker coefficient
$y \mapsto W_\psi(T y)(e)$ is a scalar multiple of $L$.

The proof applies `kpThetaSemilocalWhittakerRankOneKFinite_of_inputs` from
`KPThetaSemilocalWhittakerRankOneKFiniteReduction` to three theorems of the
Library:

1. **Isotypy at each finite place.** `KPThetaFiniteComponentKFiniteStatement` is
   obtained from `kpThetaFiniteComponentKFiniteReduction` applied to
   `kpExceptionalResidueLocalFactorizationKFiniteStatement_holds` (local
   factorization of the residue at a finite place) and
   `kpExceptionalResidueNonvanishingKFinite` (the residue does not vanish on some
   compact-finite section).
2. **The residue and its equivariance.** `kpExceptionalResidueKFinite` proves
   `KPExceptionalResidueKFiniteStatement`.
3. **The spherical case.** `kpThetaSphericalWhittakerRankOneKFinite` proves
   `KPThetaSphericalWhittakerRankOneKFiniteStatement`, the rank-one property when
   the evaluation point and the vectors outside $S$ are spherical.

The reduction proceeds one place of $S$ at a time. It uses the isotypy at that
place and the uniqueness of local Whittaker functionals at places with
$|n|_v = 1$. The spherical statement is the base case. The residue statement keeps
the span of the residues stable under right translations that are trivial at the
infinite places.

The theorem has no hypotheses. Each of its inputs is a theorem of the Library,
not an assumption.
