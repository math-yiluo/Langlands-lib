# The extension constant in spectral induction

For a p-adic base, let \(E\subseteq L\) be finite extensions in the common
closure. Use an actual local-constant system with normalized reciprocity,
\(\psi\) on \(E\), and \(\psi_L=\psi\circ\operatorname{Tr}_{L/E}\).
Both measures are supplied with proofs of Fourier self-duality. Write
\(\epsilon_E(s,x)\) for `conditionalLanglandsValue`, and similarly for \(L\).
`trivialLine` is the class of the trivial character of the Weil subgroup.
`extensionLambda` is the unit
\[
 \lambda(L/E,\psi)=
 \epsilon_E(1/2,\operatorname{Ind}_{L/E}1_L)\,
 \epsilon_L(1/2,1_L)^{-1}.
\]
The definition evaluates the Langlands constants directly. At the center,
the additional twist by \(s-1/2\) in the spectral value is zero.

The theorems take `Inductive.SystemInductionCorrectionStatement` as an
explicit hypothesis. The spectral twist commutes with induction on the
nested Weil subgroups, and it preserves virtual degree. Apply the induction
hypothesis to the half twist of the trivial line. The degree is one,
so division by its value upstairs gives `extensionLambda.eq_ratio`,
the same quotient with no spectral twist. Applying the induction law to
the twist of any exact virtual class \(x\) now gives
`extensionLambda.induce_value` for all \(s\in\mathbb C\),
\[
 \epsilon_E(s,\operatorname{Ind}_{L/E}x)
 =\lambda(L/E,\psi)^{\deg_L x}\epsilon_L(s,x).
\]
This calculation uses the Library's base-field degree on both Weil subgroups.
The integer power accommodates virtual differences.

In AGIKMS, *Local intertwining relations and co-tempered A-packets*,
arXiv:2410.13504v3, Lemma 2.2.2, pp. 40–41, take the paper's quadratic
extension as \(L/E\). The degree of the tensor constituent upstairs is
\(k n_0\). `extensionLambda.tensor_value` uses this dimension as a hypothesis
and recovers exactly the paper's \(\lambda_0\). Remark 2.6.1, pp. 51–52,
uses the same correction for a general extension and the conjugate additive
character. These are consequences for the supplied common-closure epsilon
system. Identifying the constituents, transporting the L-factors and
comparing with Shahidi factors are separate requirements.
