# Relative Lie algebra cohomology of Harris discrete-series packet members

`Langlands.Shimura.KottwitzReal.harrisPacketCohomology` proves
`HarrisPacketCohomologyStatement` from `Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs`.
Let $\xi$ be the complex coefficient representation attached to the irreducible
finite-dimensional coefficient $\rho$, with central character $\chi$. Fix a Haar
measure $\mu$ on the norm-one group and a representation $P$ satisfying
`IsPacketMember D C ρ μ χ P`. Write $G$ for the real points of the similitude
group, $Z$ for their centre and $K_\infty$ for `D.archimedeanCentralizer C`.
Then `relativeCohomology D C ρ P i` has dimension

$$
\dim_{\mathbb C} H^i(\mathfrak g,K_\infty;P\otimes\xi)
=\begin{cases}
|\pi_0(G/Z)| & i=n-1,\\
0 & i\ne n-1.
\end{cases}
$$

## Proof

`harrisPacketDecomposition` writes the $K_\infty$-finite vectors of $P$ as
an internal direct sum of irreducible $(\mathfrak g,K_\infty)$-modules indexed
by `Fin (componentCount D.rationalInvolution)`. Each summand is stable under
both actions, so `harrisPacketSummandCohomology` applies to it with the same
coefficient. It gives dimension one in degree $n-1$ and zero otherwise.

The proof supplies these two theorems to `harrisPacketCohomologyReduction`.
The reduction uses finite dimensionality of the relative cohomology and
additivity of its dimension over the internal direct sum. In degree $n-1$
the sum counts the indices, giving `componentCount D.rationalInvolution`.
In every other degree all terms vanish.

## Sources

Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties* (1992), p. 659, gives the decomposition that accounts for the
component factor. Borel and Wallach, *Continuous Cohomology, Discrete Subgroups,
and Representations of Reductive Groups*, second edition (2000), Theorem II.5.3,
p. 41, give the discrete-series cohomology calculation. II.5.4–5.7, pp. 41–43,
discuss passage between groups and their components. Here the calculation
applies separately to the irreducible summands for the Harris pair.
