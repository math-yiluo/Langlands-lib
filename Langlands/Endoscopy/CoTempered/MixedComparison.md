# The comparison data of Lemma 4.4.4 from Aubert duality and transfer

The module states how the comparison `MixedPairing.Comparison D y x` arises from the inputs of the proof of Lemma 4.4.4 in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, printed pp. 89–91. In that lemma $\psi$ is an A-parameter satisfying Hypothesis 4.4.2 and $\widehat\psi$ is its Aubert dual. Here the key $y$ plays the role of $\psi$ and $x$ the role of $\widehat\psi$. In the inductive case (c) of §7.6 the lemma is applied through Corollary 4.5.3 to the parameter $\widehat{\psi'}$, so there $y$ is the hatted key.

## The commutation clause and the constructor

`MixedComparison.Commutes D move dual sign pos neg` is the clause `MixedPairing.Comparison.commute` for prescribed data. Here `move` is an additive isomorphism of the groups of component representatives (in the application, the identification $e(\rho,a,b)\mapsto e(\rho,b,a)$), `dual` is the equivalence $\pi\mapsto\hat\pi$ of irreducibles, `sign` is $\beta(\pi)$, and `pos s`, `neg s` are the comparisons on the two endoscopic factors at $s$ and `move s`. The clause asks that every test at $x$ supported on the component allowed by `move s` be, at the level of characters, a finite sum of supported tests $t_j$ with pure matching pairs $h_j$. It also asks that
$$\frac{1}{(G:G^\circ)}\sum_{\pi\in\Pi_\psi}\langle s\cdot s_\psi,\pi\rangle_\psi\,\beta(\pi)\,\Theta_{\hat\pi}(f)=\sum_j\prod_{\kappa=\pm}\frac{1}{(G_\kappa:G_\kappa^\circ)}\sum_{\pi_\kappa}\langle s_{\psi_\kappa},\pi_\kappa\rangle\,\beta(\pi_\kappa)\,\Theta_{\hat\pi_\kappa}(h_{j,\kappa}).$$
This is the first displayed chain in the proof of Lemma 4.4.4 (2), evaluated on matching pairs. The factor signs and duals are those of `pos s` and `neg s`.

`MixedComparison.comparison` assembles a comparison from an equality of the two groups, `move` with its determinant condition, `dual`, a sign with square one, the twist comparison for a full even orthogonal group, the factor comparisons and the commutation clause. Each field of the result is the given datum, by definition.

## The statement

`MixedComparisonStatement` takes keys $y,x$ of one packet table with transfers `D`, a duality `J : B.Duality`, an equality of the groups of $x$ and $y$, `move`, and `dual` agreeing with `J.dual` (as a heterogeneous equality). It also takes the following hypotheses.

- For a full even orthogonal group: component tests at $x$, determinant twists on both groups that act on the two packets, with `dual` carrying one twist to the other and the signs of `J` invariant under the twist.
- Factor comparisons `pos`, `neg` for every $s$. The factor groups at $(x,\mathrm{move}\,s)$ equal those at $(y,s)$, and the duals and signs of the factor comparisons are those of `J`.
- Every supported test at $(x,\mathrm{move}\,s)$ is a sum of supported tests with pure matching pairs.
- A supported test with a matching pair at $(x,\mathrm{move}\,s)$ is supported at $(y,s)$, with a matching pair at $(y,s)$ whose two connected tests are the same.
- `D.EndoscopicAubert y J s` for every $s$: Aubert duality commutes with the ordinary or outer endoscopic transfer at $y$. This is the input cited in the proof from Hiraga, *On functoriality of Zelevinski involutions*, Compos. Math. 140 (2004), Theorem 1.5, and Xu, *On Mœglin's parametrization of Arthur packets for p-adic quasisplit Sp(N) and SO(N)*, Canad. J. Math. 69 (2017), (A.1).
- ECR2 at $y$, part of Hypothesis 4.4.2.
- The virtual characters of `J` at $y$ on supported tests of every component, and at the factor keys of $y$ on connected tests, are $\beta(\pi)\Theta_{\hat\pi}$. This is the identity $D(\pi)=\beta(\pi)\hat\pi$ of Theorem B.2.3 (2), (3), on the component where it is used ($D_{G^\bullet}$ in the proof).

The conclusion is the twist comparison `B.S.TwistComparison (B.packet y) (B.packet x) (MixedPairing.image dual (J.sign _))` for a full even orthogonal group, together with `MixedComparison.Commutes D move dual (J.sign _) pos neg`. With `MixedComparison.comparison`, this gives a comparison whose identification, duality, signs and factor comparisons are the prescribed ones.

The factor comparisons are inputs. For a factor with a tempered source and a co-tempered target, `PacketTable.Side.mixedFactor` supplies one. The statement does not construct factor comparisons in general (Lemma 4.4.4 (1) for the factor parameters).
