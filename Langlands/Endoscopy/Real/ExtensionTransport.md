# Equivariant transport of extensions to a fixed Hilbert space

`Langlands.Endoscopy.Real.extensionTransport` proves `ExtensionTransportStatement`.
The motivation is the use of simultaneous character twists in Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, Appendix E.1, p. 196,
(ECR) items (5)–(6) and the discussion following them
(`agikms-2410-13504-v3-pdf`). The theorem isolates the passage from equivalences
of representations to equalities of operators. It assumes the labelled family
$R$ and its twist equivalences. Constructing the packet correspondence and
proving the character identity are separate questions.

## Transport and compatibility

For each label $\rho$ choose a continuous linear equivalence $e_\rho$ from the
space $V$ of $\pi$ to that of $R_\rho$ intertwining the $G$-actions. Using
`linearAction` and the ring equivalence given by conjugation with $e_\rho^{-1}$,
Lean constructs a representation by linear endomorphisms of $V$ with

$$P_\rho(p)=e_\rho^{-1}R_\rho(p)e_\rho,\qquad p\in G\rtimes A.$$

On the copy of $G$, the intertwining equation gives $P_\rho(g,1)=\pi(g)$.
Thus the $P_\rho$ define a family $M$ of `SemidirectExtension`s.

For any bounded $G$-intertwiner $j$ from $V$ to the space of $R_\rho$, the two
intertwining equations imply that $e_\rho^{-1}j$ commutes with $\pi(g)$ for
every $g$. Since $\pi$ is irreducible and unitary,
`Langlands.Archimedean.exists_eq_scalar_of_unitary_commute` gives
$e_\rho^{-1}j=c\,\mathrm{id}_V$. Substitution of $j=c e_\rho$ gives
$jP_\rho(p)=R_\rho(p)j$ by linearity, including when $c=0$.

## Twists and uniqueness

Fix a character $\chi$ of $A$ and put $\sigma=\rho\otimes\chi$. Take the
equivalence $f$ supplied by `MatchesUpToEquivalence`, so that
$R_\sigma(p)f=\chi(p_A)fR_\rho(p)$, where $p_A$ denotes the projection to $A$.
Since $\chi(1)=1$, the composite $j=f e_\rho$ intertwines the $G$-actions for
$\sigma$. Compatibility at $\sigma$ now gives

$$jP_\sigma(p)=R_\sigma(p)j=\chi(p_A)jP_\rho(p).$$

Injectivity of $j$ gives exactly `IsEquivariantMatching`. In particular, no
coherence between $e_\sigma$ and $f e_\rho$ is needed.

For any other compatible family $N$, apply its compatibility to $e_\rho$
itself. Both $e_\rho N_\rho(p)$ and $e_\rho P_\rho(p)$ equal $R_\rho(p)e_\rho$.
Cancelling $e_\rho$ and using extensionality proves $N=M$. This uniqueness is
relative to the supplied family $R$.
