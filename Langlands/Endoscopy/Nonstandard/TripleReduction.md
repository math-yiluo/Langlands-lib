# Reduction of nonstandard transfer to the nonstandard fundamental lemma

`TripleReductionStatement` is the implication
$$
 \text{Ngô's nonstandard fundamental lemma}\quad\Longrightarrow\quad
 \text{nonstandard transfer for both directions in characteristic zero}.
$$
The sole premise is `Langlands.Ngo.NonstandardStatement` in [Ngo.Nonstandard.FundamentalLemma](../../Ngo/Nonstandard/FundamentalLemma.md), with all six universe parameters set to zero, as appropriate for the fields and root data in `TripleTransferStatement`. This is Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, §§1.12.1–7, especially Theorem 1.12.7 and the preceding paragraph on p. 25 (`ngo-2010-fundamental-lemma-published`, SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`). Over a finite field disc with ring $R=k[[t]]$, under the good-characteristic and Coxeter bounds there, its equality is
$$
 SO_{a_1}(\mathbf 1_{\mathfrak g_1(R)},dt_1)
 = SO_{a_2}(\mathbf 1_{\mathfrak g_2(R)},dt_2).
$$
The parameters are integral with regular semisimple generic fibers. The ambient integral subgroups have volume one and the two centralizer measures match via the torus comparison.

The conclusion is [TripleTransferStatement](TripleTransfer.md), following Waldspurger, *L’endoscopie tordue n’est pas si tordue*, §1.7, pp. 13–15 and §3.10, p. 39 (`waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256 `5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`). The local fields are now nonarchimedean of characteristic zero. For **each** compactly supported locally constant test on either Lie algebra one must find a test on the other with equal stable orbital integrals for every corresponding regular pair. The equality uses fixed ambient Haar measures and centralizer measures transported through the Lie isomorphism and the local exponential. There is no residue bound in the conclusion.

## Scope of the implication

This is a derived reduction. It includes the passage between characteristics, the comparison of measure conventions, and the passage from integral tests at good primes to arbitrary tests at the given place. Waldspurger’s §4.10, p. 52 specifies the unramified characteristic-zero integral test with unit root and coroot scales at the residue prime. That equality is distinct from the equal-characteristic premise. Section 1.8 uses nonstandard transfer as a hypothesis in the reduction of twisted transfer.

Two precedents explain the formulation. Waldspurger, *Endoscopie et changement de caractéristique*, Proposition 9.1 and Corollaries 9.2–3, pp. 69–71 (`waldspurger-endoscopie-changement-caracteristique-preprint`, SHA-256 `17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`), compares ordinary endoscopic integrals over fields with the same residue field. His *Le lemme fondamental implique le transfert*, §§1.2–1.4 and 1.7, pp. 155–157 (`waldspurger-1997-le-lemme-fondamental-implique-le-transfert`, SHA-256 `a3f4cec3908ab9bb74c8f9c4988091700951568daf279c9f1549222406dbba21`), uses fundamental lemmas at almost all finite places of global data in ordinary endoscopy. The implication here requires the nonstandard comparison and assumes neither a change-of-characteristic theorem nor a local transfer assertion as a second premise.
