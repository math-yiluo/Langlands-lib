# Finiteness of the localization kernel and cyclic vanishing

For a number field $F$ put $\Gamma=\operatorname{Gal}(\bar F/F)$. Let $M$ be a finitely generated abelian group with a $\Gamma$-action $\rho$ having open kernel. Let $Z=\operatorname{Hom}(M,\mathbb C^\times)$ have the contragredient action and the discrete topology for cohomology. The group `kerOne ρ hρ` in [Centre](Centre.md) is
\[
 \ker^1(F,Z)=\ker\left(H^1_{\mathrm{cts}}(\Gamma,Z)\longrightarrow
 \prod_v H^1_{\mathrm{cts}}(\Gamma_v,Z)\right),
\]
with all places included. `KerOneStatement` asserts that this group is finite. If $\Gamma/\ker\rho$ is cyclic it asserts in addition that the kernel is trivial. This includes trivial and quadratic actions, even with torsion in $M$.

The finiteness assertion supplies the denominator in Kottwitz, *Stable trace formula, cuspidal tempered terms* (1984), §3.4.1, printed p. 621 and §5, (5.1.1), p. 625, where $\tau_1(G)=|\pi_0(Z(\widehat G)^\Gamma)|/|\ker^1(F,Z(\widehat G))|$. It also supplies the two orders in Arthur, *The Endoscopic Classification of Representations* (2013), §3.2, p. 136, where $k(G,G')=|\ker^1(F,Z(\widehat G'))|/|\ker^1(F,Z(\widehat G^0))|$. The cyclic case is a derived specialization for evaluating these orders. Its mathematical origin is detection on cyclic subgroups by Frobenius elements. The statement assumes neither a finite localization kernel nor a chosen finite extension through which the cohomology classes factor.
