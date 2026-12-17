# An eigenvalue estimate on an invariant subspace

For a Lie homomorphism $j:Q\to L$, a representation $\tau$ of $Q$ and
a subspace $D$, `HasGradingBound` tests any $x\in Q$ such that $jx$ is
in the derived algebra of $L$ and both adjoint operators at $x,jx$
admit bases with real diagonal entries. Write $P_Q(x)$ and $P_L(jx)$
for half the sums of the positive diagonal entries with multiplicities.
The test requires

$$
 \operatorname{Re} z \le P_L(jx)-2P_Q(x)
$$

for any eigenvalue $z$ of $\tau(x)$ with a nonzero eigenvector in $D$.
The two finite index types have independent universe parameters.
`IsRealAdBasis.half_eq` proves basis independence using the trace
identity `IsRealAdBasis.sum_eq`.

For finite dimensional $Q,L$ and a symmetric weight basis for $j$,
`ShiftBound.central` shows that a weight $\mu$ satisfying the bound of
`VoganLieDirections` gives this estimate throughout the central eigenspace
of its shifted character in a locally finite representation of $Q$.
Choose a split Cartan containing $x$ and a real regular chamber element
$Y'$ compatible with it. By `central_eigenvalue_le`, a highest weight
$\nu$ for that system dominates $z$ in real part at $x$ and gives the
same central character. The parameter $\Lambda=\nu+\rho_{Y'}$ matches
the original shifted weight under `exists_transportsBases`.

The identification takes $x$ to an allowed grading direction by
`TransportsBases.derived` and `TransportsBases.real_basis`. The latter
transports the full adjoint spectrum, and the Lie automorphism inducing
the identification transports the spectrum on $Q$. Thus the complementary
positive half sum in the shift bound is $P_L(jx)-P_Q(x)$. Subtracting
$\operatorname{Re}\rho_{Y'}(x)=P_Q(x)$ gives the displayed estimate.

Finally `exists_gradingBound` uses `exists_shiftBound` to supply a
nonzero $Q$-invariant subspace satisfying the estimate. It assumes $j$
injective, $L$ of central radical and a nonzero representation of $L$ on
a complex inner product space. Its restriction is locally finite with a
unitary form whose conjugation preserves the original Cartan and negates
the chosen real regular element. The enveloping center of $L$ acts by a
character admitting a parameter on a split Cartan satisfying
`ImaginaryOnDerived`. The resulting subspace is the central eigenspace
for $Q$ containing the highest vector supplied by `exists_shiftBound`.
