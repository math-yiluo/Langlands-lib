# Dependence on the exponent in the compact picture

`InducedTrace.common_trace` proves trace class and entire dependence of the
trace for ordinary tests on the common Hilbert space of normalized induction.
The group is of inner type and the inducing Hilbert representation $\sigma$
of the zero Levi is irreducible and unitary.

## Change of exponent

Knapp, *Representation Theory of Semisimple Groups* (1986), §VII.1, printed
p. 169, gives the compact action after (7.3a). Clozel and Delorme,
*Le théorème de Paley–Wiener invariant pour les groupes de Lie réductifs.
II* (1990), §1.3, printed p. 198, describe the independence of the
restrictions to $K$ from the exponent. Here $K$ is exactly
`R.maximalCompact`. The equality `normalizedInductionSpace_eq` gives an
isometry `identify` from the space at zero to the space at $\nu$, acting
as the identity inside $L^2(K,\sigma)$. Conjugate the induced actions by
this isometry. The resulting `action` is continuous for each exponent.

Write $H_P$ for `iwasawaHeight`, the split coordinate of the inducing
factor in the decomposition of $G$ into $K$ times the inducing subgroup.
In the ambient $L^2$ space `action_formula` gives

$$
 \pi_\nu(g)x = m_{g,\nu}\,\pi_0(g)x,\qquad
 m_{g,\nu}(k)=\exp(-\nu(H_P(g^{-1}k))).
$$

Indeed the function $y\mapsto\exp(-\nu(H_P(y)))$ has right covariance
$-\nu$ by `iwasawaHeight_mul_inducing` and equals one on $K$ by
`iwasawaHeight_compact`. Apply `normalizedInductionRep_inductionMul` with
these two exponents $\nu,-\nu$. The multiplier on the input is one and
that on the output is the restriction of the left translate. This also
proves `action_compact`, since $g^{-1}k$ belongs to $K$ when $g\in K$.

## Holomorphy and bounds

For compact $X$ and continuous $a:X\to G$, the map
$\nu\mapsto -\nu\circ H_P\circ a$ into $C(X,\mathbb C)$ is complex linear
and continuous by finite dimensionality of the source. Its Banach algebra
exponential is entire and evaluation commutes with the exponential.
`differentiable_multiplier` applies first to $X=K$, $a(k)=g^{-1}k$.
The bounded linear multiplication operator `compactMul`, evaluated on
$\pi_0(g)x$ and paired with $x$, gives an entire diagonal coefficient.
Next use $X=D\times K$ for a compact subset $D$ of $G$ and
$a(g,k)=g^{-1}k$. The image of a compact parameter set has bounded sup
norm, simultaneously for all $g\in D$. Unitarity at zero
(`isUnitary_normalizedInduction`, cf. Knapp §VII.2, property (1), printed
pp. 169–170) now gives a uniform operator bound via `compactMul`.

The bound `inductionTypeBound_of_irreducibleUnitaryMultiplicity` applied
with `irreducibleUnitaryMultiplicity` gives a linear compact-type
multiplicity bound at zero. Since the action there is unitary,
`exists_hilbertBasis_compactIntegration_bound` applies with the identity
change of Hilbert space. The same compact action occurs at every exponent.
`trace_of_fixed_compact` uses the resulting single basis and estimate in
`entire_integrated_trace` from `UniformInducedTraceBound`. This argument
uses the full maximal compact subgroup throughout, including when it is
disconnected.
