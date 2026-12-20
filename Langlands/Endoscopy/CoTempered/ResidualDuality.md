# The two residual self-dualities

The raw normalizations in Step 3 of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Theorem 6.5.1,
pp. 114–116, use duals of the residual parameters. To compare their quotient
with the scalar on p. 114, `TraceGammaStatement` uses the self-dualities of
$\psi_0$ and $\phi_{\pi_0}$ with the appropriate action on $W_E$.

`MainDiagram.ResidualDualityStatement` is a derived criterion for this input.
Fix a scalar datum `D` with a `StarKeyData` realization. In particular the
trace of $\psi_0$ agrees with the inducing key on both special linear factors.
Take a separate classical parameter key for the tempered part $\tau_0$ of
the standard module of $\pi_0$. Assume that the trace of $\phi_{\tau_0}$
agrees with this key, independently of the Arthur variable, in Weil
coordinates over the same base. Assume complete reducibility of the full matrix
representations of $\psi_0$ and $\phi_{\pi_0}$. Assume also that the latter is
simultaneously conjugate to the standard direct sum

$$
\phi_{\tau_0} \oplus \bigoplus_{\eta\in m} (\eta\oplus {}^c\eta^\vee),
$$

where $m$ is a multiset of general linear parameters. The conjugation $c$
is the identity for the ordinary groups and uses the chosen lift for the
unitary groups. The conclusion `D.factors.ResidualDual` gives both
intertwiners with the corresponding conjugate duals, without specifying
parity. The criterion does not establish the standard direct sum formula or
complete reducibility.

For even Arthur length, $\kappa=1/2$ and $\tau=\tau_0$. One can then
use `T.τ`, `T.fieldτ`, `D.φτ` and `T.residualParam` from the given realization
`T`. For odd length the selected summand has a tempered part $\tau$ in
the induction of the central segment against $\tau_0$. The criterion
retains $\tau_0$ in the decomposition of $\phi_{\pi_0}$ in either case,
as in Definition 6.4.1 and the rows of the main diagram.
