# Trace character invariance for the two mixed gamma factors

`MainDiagram.traceGamma` proves `MainDiagram.TraceGammaStatement`. For
$\psi_E=\psi_F\circ\operatorname{Tr}_{E/F}$ and self-dual measures, it gives

$$
\gamma_A(s,\phi_A\otimes Y^\vee,\psi_E)
  = \gamma_A(s,{}^c\phi_A\otimes Y,\psi_E)
\qquad (Y=\phi_{\psi_0},\ \phi_{\pi_0}).
$$

Here $\phi_A$ is the L-parameter of the GL block. These two identities
give the mixed quotient in Step 3 of AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Theorem 6.5.1, pp. 115–116. Proposition A.1.2 on p. 139 compares quotients
under a determinant hypothesis. The trace character lets us prove each
identity independently, without comparing the residual determinants or
infinitesimal parameters.

## Conjugation and induction

Let the Weil action on $W_E$ be $c(a)=w^{-1}aw$. In the equivariant-function
realization of induction to $W_F$, the map $f(y)\mapsto f(w^{-1}y)$ changes
the inducing action to its pullback along $c$. Its inverse uses $w$ and both
maps commute with right translations. `translateInduction` implements this
with the explicit rebracketing of the subgroup inside the fixing subgroup
of the base field. `induce_conjugate` follows by restricting the given
Weil–Deligne equivalence to the underlying representations and inducing it.
The two induced virtual classes agree.

`trace_epsilon` applies the induction formula `extensionLambda.induce_value`
with `Inductive.systemInductionCorrection` to each class. The underlying
representations have equal rank, so the same power of the extension unit
cancels in $\mathbb C^\times$. Conversion from the centered Langlands
value to the Deligne value gives equality of the two Weil epsilon functions
for the trace character and its self-dual measure. `trace_gamma` uses
`normalizedGamma_factor` to separate this value from the correction on
inertia invariants and the quotient of L-factors. The latter product agrees
by `monodromyFactor_conjugate` because the lift preserves the Weil norm.

## The two residual parameters

For `mixed_trace`, conjugate the whole tensor $\phi_A\otimes Y^\vee$. In the
ordinary case this step is the identity. In the quadratic case use
`trace_gamma`. The norm diagonal is fixed, so the first tensor factor is
precisely the L-parameter associated to the conjugate GL block. On the other
factor use the self-duality intertwiner from $Y$ to the translated dual.
Tensor this intertwiner with the identity to apply `normalizedGamma_congr`.

The norm diagonal also restricts the residual A-parameter's form to its
associated L-parameter. Thus `mixed_trace` applies to both mixed factors.
Rewriting the numerator `mixedA` and denominator `mixedL` gives
`StarFactors.ratio` as an equality of functions with total division.
This step requires no cancellation of potentially vanishing gamma values.

The two lifts represent the same reflection, so `diagramNormalization`
gives the common factorization for both multipliers. On a punctured
neighborhood of zero the common factor and both mixed factors are
nonzero. The proof leaves the analytic specialization at zero in Step 4
separate.
