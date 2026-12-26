# Recovering the multiplicity of each class and component character

`packetDetermination` proves [`PacketDeterminationStatement`](PacketDetermination.md). Fix a key $x$ of a [local packet table](LocalPackets.md) $B$ and two packets $P,Q$ at $x$. An occurrence $j$ of $P$ has a label $\pi_j$, an admissible irreducible class of the group $G$ of the parameter $B.P(x)$, and a component character $\chi_j$ of the full component quotient $\mathcal S$. Write $[s]\in\mathcal S$ for the class of a representative $s$, $s_\psi$ for the Arthur shift `sArthur` and $n$ for the index of the kind of $G$. The [normalized distribution](../ECR/Distribution.md) is
$$\Theta_P(s,f)=\frac1n\sum_j\chi_j([s+s_\psi])\,\theta_{\pi_j}(f).$$
The statement asks that agreement of $\Theta_P$ and $\Theta_Q$ on all tests, or on the tests with the ECR2 support when the even orthogonal twist comparison is supplied, is equivalent to `P.Matches Q (Equiv.refl _) (AddEquiv.refl _)`: a bijection of occurrences preserving both labels and characters.

## Reverse implications

`PacketTable.distribution_of_matches` in [`LocalAubertProof`](LocalAubertProof.md) reindexes the finite sum along such a bijection and gives $\Theta_P(s,f)=\Theta_Q(s,f)$ for all $s$ and $f$. This proves both reverse implications. The second needs neither the support condition nor the twist comparison.

## Removing the shift and the normalization

`ECR.Spectrum.distribution_shift` in [`SupportedBranching`](../ECR/SupportedBranching.md) states
$$n\,\Theta_P(s+s_\psi,f)=\sum_j\chi_j([s])\,\theta_{\pi_j}(f),$$
because $s_\psi+s_\psi=0$ in the $\mathbb F_2$-vector space of representatives and $n\neq0$. With `ECR.Spectrum.weightedValue_single` in [`FormalCharacters`](../ECR/FormalCharacters.md), agreement of the distributions at $(s+s_\psi,f)$ gives
$$\sum_j\chi^P_j([s])\,\theta_{\pi^P_j}(f)=\sum_k\chi^Q_k([s])\,\theta_{\pi^Q_k}(f).\qquad(\ast)$$
In the proof this is the local fact `shift`.

## Forward implication on all tests

Every element $b$ of $\mathcal S$ is a class $[s]$ (`mkQ_surjective`), so $(\ast)$ holds for every $b$ and every test. The characters $\theta_\pi$ of $G$ are linearly independent by `localIndependence.2 B x` ([`LocalIndependenceProof`](LocalIndependenceProof.md)). Hence `ECR.Spectrum.branching_iff` turns $(\ast)$ into `P.Branching Q (AddMonoidHom.id _) (fun π => Finsupp.single π 1)`, the identity
$$\sum_j\chi^P_j(b)\,[\pi^P_j]=\sum_k\chi^Q_k(b)\,[\pi^Q_k]\qquad(b\in\mathcal S)$$
in the free complex vector space on the irreducible classes, where $[\pi]$ is the basis vector of $\pi$.

## Forward implication on supported tests

A test $f$ satisfies the ECR2 support condition at $s$ exactly when it does at $s+s_\psi$ (`ECR.Spectrum.support_shift`), since $s_\psi$ has determinant parity zero (`ECR.Parameter.det_sArthur`). So agreement on supported tests gives $(\ast)$ for every supported pair $(s,f)$. This is `SupportedIdentity P Q id (fun π => Finsupp.single π 1)`. `ECR.Spectrum.SupportedIdentity.branching` gives the same `Branching` identity as above. It is applied with the identity on representatives and on $\mathcal S$, for which the determinant condition holds by `rfl`, and with the linear independence above. In the full even orthogonal case it uses the supplied `TwistComparison`: a test is split into its parts on the two components, and the part outside the component prescribed by the support condition contributes zero to both packet sums by the determinant actions. In the other families the support condition is vacuous and the comparison is not used.

## Extracting the multiset of marks

`PacketDetermination.matches_of_branching` turns the `Branching` identity into a matching. Let the mark of an occurrence be the pair $(\pi_j,\chi_j)$ (`PacketDetermination.mark`). The `Branching` identity is a `WeightedIdentity` with the vectors $[\pi^P_j]$ and $[\pi^Q_k]$. Since $\mathcal S$ is finite, finite Fourier inversion, `PairedPacket.WeightedIdentity.coefficients` in [`DerivativeFourier`](../Packet/DerivativeFourier.md), gives for every character $\chi$
$$\sum_{j:\ \chi^P_j=\chi}[\pi^P_j]=\sum_{k:\ \chi^Q_k=\chi}[\pi^Q_k].$$
The pullback of $Q$ along the identity, which appears on the right of that lemma, is $Q$ by definition. `PacketDetermination.coefficient_mark` shows that the coefficient of $\pi$ on either side is the number of occurrences with mark $(\pi,\chi)$. Since $\mathbb N\to\mathbb C$ is injective, the fibres of the two mark maps over each $(\pi,\chi)$ have the same finite cardinality, possibly zero. `Fintype.equivOfCardEq` chooses a bijection on each fibre. `Equiv.ofFiberEquiv` glues these into a bijection $e$ of occurrences with $\mathrm{mark}(e\,j)=\mathrm{mark}(j)$ (`Equiv.ofFiberEquiv_map`). The first component of this equality gives preservation of labels and the second gives preservation of characters.

No step assumes that a pairing is injective or that a packet is multiplicity-free.
