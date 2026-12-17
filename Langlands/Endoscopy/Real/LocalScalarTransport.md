# Transport of the local comparison scalar

`Langlands.Endoscopy.Real.localScalarTransport` proves
`LocalScalarTransportStatement`, defined in the module
`Langlands.Endoscopy.Real.MezoProductStatement`.
It isolates the use of a common auxiliary parameter in the proof of
AGIKMS, Lemma E.3.1. After fixing identifications of real groups, condition
(♭) on p. 198 prescribes the same $\phi_{\rm gen}$ at the auxiliary real
places of both globalizations. To use one scalar $c(\phi_{\rm gen})$ in
both products on p. 199, one needs to compare the two local distributions
under those identifications.

## Proof

Let $P,Q$ be `LocalFormPair`s with test spaces in independent universes
$u,v$. Write $N$ for the twisted form and $S$ for the stable form on the
available tests. The linear equivalence $e:P.\mathrm{Test}\to Q.\mathrm{Test}$
satisfies $N_Q\circ e=N_P$ and $S_Q\circ e=S_P$. Suppose $N_P=cS_P$ and
choose $x$ with $S_P(x)\ne0$ from `P.HasNonzeroTest`. The stable pullback
gives $S_Q(e x)=S_P(x)\ne0$, witnessing `Q.HasNonzeroTest`.

For each test $y$ of $Q$, surjectivity gives $y=e t$. Evaluating the
pullbacks and the identity on $P$ gives

$$
N_Q(y)=N_P(t)=c S_P(t)=c S_Q(y).
$$

Linear map extensionality yields $N_Q=cS_Q$. If also $N_Q=bS_Q$, evaluate
$bS_Q=cS_Q$ at $e x$ and cancel the nonzero right factor $S_Q(e x)$ to get
$b=c$. This works for every $c\in\mathbb C$, including zero.

## Application to real groups

For `Mezo.pair`, $N$ is the Whittaker-normalized trace and $S(f)$ is the
stable product evaluated on the Artin transfer of $[f]$. A specialization
of `MezoProductStatement` can supply the first identity and witness once
its packet, transfer, spectral sum, isolation and detection hypotheses
have been established. The witness must detect the stable product on the
transfer image. Nonvanishing elsewhere on the endoscopic test space would
leave the cancellation unjustified.

An application must realize the common parameter and its embeddings,
construct the equivalence on the available tests, and verify both pullback
equalities. This requires comparing the pinned action, Whittaker datum and
normalized intertwiner for the trace, as well as the transfer factors,
stable packets and Haar and quotient measures. Transport then gives the
same scalar at every such place. The global product identities, cancellation at
finite places and the deduction that the scalar is one from two
consecutive degrees are separate steps.

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Appendix E.3, printed pp. 197–199, Lemma E.3.1 and
its proof. The retained PDF `agikms-2410-13504-v3-pdf` has SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
