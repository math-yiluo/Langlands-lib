# The nonidentity character in matrix coordinates

`ComparisonStatement` compares the dual groups in the regular elliptic
class calculation with the actual [matrix datum for the coefficient](../../Coefficient/SL2Centres.md).
Fix a quadratic intermediate field $E$ of $\overline F/F$, any
[presentation](TraceIndex.md) by a square root, a [torus model](Realization.md)
for that presentation and a [torus datum](LabesseLanglands.md) in the
specified matrix coordinates. The comparison applies to every such
choice.

## Fixed points

Both $X_*(T)$ and $X_*(T_1)$ have Galois kernel exactly $\Gamma_E$.
Here $T_1$ is the actual preimage in the derived cover. The two
embeddings of the quadratic algebra are permuted through this quotient,
so the integral action on their sum-zero lattice is the sign action of
Labesse–Langlands, §2, p. 729. The character lattice $M_H$ of the dual
endoscopic centre in `SL2Coordinates` has the same action.

`Corresponds` requires an equivariant integral isomorphism
$e:M_H\to X_*(T_1)$ and a group isomorphism
$$
j:\mathfrak K(T/F)\longrightarrow Z(\widehat H)^\Gamma
$$
whose matrix value at $\kappa$ is the point with character
$x\mapsto\kappa(e(x))$. This uses the evaluation equivalence of the
centre model. Every nonidentity $\kappa$ must give the actual element
$s$ of the datum. In the [adjoint realization](../../../Endoscopy/Data/SL2EllipticTorus.md)
this is $\operatorname{diag}(-1,1,-1)$. A reversal of the integral
generator gives the same sign. This identifies the point in the
nontrivial term on p. 756 of Labesse–Langlands.

## Relative Tamagawa factors

The statement requires triviality of both [localization kernels](../KottwitzBoundary.md)
on the dual side. The ambient dual centre is trivial, and the dual
torus action factors through a cyclic group of order two, the case of
[`KerOneStatement`](../../Coefficient/KerOne.md) with vanishing kernel.
The two fixed groups have orders one and two and are finite, hence
have those component orders.

`HasCoefficientFactors` requires that `tauOne` for each of these two
lattice actions agrees with the corresponding `CentreModel.tau`.
The values are $1$ for the group and $2$ for the torus. Thus the
ratio in the lemma on p. 395 of Kottwitz is the reciprocal Kottwitz
group order, since the cokernel in (9.6.3) has order one. With the
automorphism factor of §9.4 the resulting equality is
$$
\iota(G,T_E)=|\mathfrak K(T/F)|^{-1}
               |\operatorname{Out}(T_E,s,\eta)|^{-1}.
$$
These are relative factors defined by dual centres and continuous
Galois cohomology. No comparison with adelic volumes is assumed here.

## Sources

* Labesse and Langlands, *L-indistinguishability for SL(2)*,
  `labesse-langlands-1979-l-indistinguishability-sl2`,
  `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`,
  §2, p. 729, case (b), and §5, p. 756, nontrivial character and (5.9).
* Kottwitz, *Stable trace formula: elliptic singular terms*,
  `kottwitz-1986-elliptic-singular-terms`,
  `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`,
  §9.4, p. 393, §9.6, (9.6.3) and the lemma on pp. 394–395,
  and Lemma 9.7, p. 396.
