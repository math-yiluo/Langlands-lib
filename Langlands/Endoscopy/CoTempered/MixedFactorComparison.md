# The factor comparison of Lemma 4.4.4 (1) for two ordered sides

The module states the identity of stable distributions in the proof of Lemma 4.4.4 (1) in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, printed pp. 89–91. There $\psi$ is an A-parameter satisfying Hypothesis 4.4.2, $\widehat\psi$ is its Aubert dual, and the proof shows
$$\beta(\psi)\sum_{\hat\pi\in\Pi_{\widehat\psi}}\langle s_{\widehat\psi},\hat\pi\rangle_{\widehat\psi}\,\Theta_{\hat\pi}(f_G)=\sum_{\pi\in\Pi_\psi}\langle s_\psi,\pi\rangle_\psi\,\beta(\pi)\,\Theta_{\hat\pi}(f_G)$$
for every $f_G\in C_c^\infty(G^\circ)$ which is the transfer of a test $\tilde f$ on the twisted group $\GL_N(E)\rtimes\theta$, through the chain: ECR1 at $\widehat\psi$, the definition of $\beta(\psi)$ by $D_{\tilde\GL_N(E)}(\tilde\pi_\psi)=\beta(\psi)\,\tilde\pi_{\widehat\psi}$ on the twisted coset (§4.1), the compatibility of twisted Aubert duality with the twisted endoscopic character identity (Xu, *On Mœglin's parametrization of Arthur packets for p-adic quasisplit Sp(N) and SO(N)*, Canad. J. Math. 69 (2017), (A.1)) together with ECR1 at $\psi$, and $D_{G^\circ}(\pi)=\beta(\pi)\hat\pi$ (Theorem B.2.3). Every $f_G$ is such a transfer. Divided by $(G:G^\circ)$, this identity is the field `compare` of `MixedPairing.Factor` with `beta` equal to $\beta(\psi)$, signs $\beta(\pi)$ and duality $\pi\mapsto\hat\pi$.

## The statement

`MixedFactorComparisonStatement` is stated for the packets of two ordered sides, as they occur in the endoscopic data `D.E` of a table with transfers `D`: `source : B.Side y L` and `target : B.Side x M`, whose packets are `source.eq ▸ B.packet source.key` and `target.eq ▸ B.packet target.key`. The key `source.key` plays the role of $\psi$ and `target.key` that of $\widehat\psi$. The statement takes a duality `J : B.Duality`, an equality `hg` of the two factor groups, an equivalence `dual` of irreducibles agreeing with `J.dual` (as a heterogeneous equality), a scalar $\beta$ and a twisted distribution `T` on the twisted coset of `source.key`, the dual of the twisted GL character there. Its hypotheses are:

- ECR1 at `source.key` and at `target.key`;
- `D.PrincipalAubert source.key J (D.L source.key).extendedTheta T`: whenever the twisted GL character of `source.key` is the transfer of a finite virtual character $v$, `T` is the transfer of the dual of $v$ given by `J`;
- every connected test of the target factor group, moved to `source.key` along `hg` and the side, is matched by a twisted test of `source.key`;
- every such matching pair $(f,t)$ at `source.key` gives a matching pair $(f',t)$ at `target.key`, on the same connected test, with $T(f)=\beta\,\Theta_{\tilde\pi_{\widehat\psi}}(f')$, the twisted GL character of `target.key`; this is the identity $D_{\tilde\GL_N(E)}(\tilde\pi_\psi)=\beta(\psi)\tilde\pi_{\widehat\psi}$ read through the principal matchings of the two keys;
- on connected tests at `source.key`, the virtual character of `J` at the identity component is $\beta(\pi)\,\Theta_{\hat\pi}$, with the signs and duality of `J`.

The conclusion is that, for every connected test $t$ of the target factor group,
`MixedPairing.transformed (source.eq ▸ B.packet source.key) dual (J.sign _) t` equals $\beta$ times `B.S.connectedValue target.factor.param (target.eq ▸ B.packet target.key) t`. Together with $\beta^2=1$ and the squares of the signs of `J`, the anonymous constructor of `MixedPairing.Factor` then gives a factor comparison whose duality is `dual`, whose signs are those of `J` and whose scalar is $\beta$.

No degree or co-temperedness condition occurs: the statement applies to any pair of sides, in particular to the positive factors of the mixed comparison at every endoscopic element, including the identity element, where the positive factor is the whole parameter. For a factor with a tempered source and a co-tempered target, `PacketTable.Side.mixedFactor` constructs a factor comparison directly.

This file states the result and does not prove it.
