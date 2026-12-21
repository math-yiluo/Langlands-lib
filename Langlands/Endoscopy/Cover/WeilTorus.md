# Local Weil groups, unitarity and twisting

`WeilTorusStatement` applies the cochain description of genuine characters to the following continuous projections.

* For a nonarchimedean local field $k$ of characteristic zero and a chosen separable closure $E$, `Weil.Local.SepClosed.localProjection k E` is the projection of the integer Frobenius pullback to $\operatorname{Gal}(E/k)$ in `Langlands.Weil.Local.Assembly`.
* Over $\mathbb R$, `Weil.Archimedean.RealWeil.toGalois` is the projection of the nonsplit real Weil group, sending $j$ to complex conjugation.
* Over $\mathbb C$, `Weil.Archimedean.ComplexWeil` is $\mathbb C^\times$ and the projection is trivial. The statement also asserts bounded cochain lifting here, since the normalized two-cocycle group of the trivial group is trivial.

For each projection `WeilTorusAt` takes the ordinary torus correspondence `IsOrdinaryTorusLLC` and `BoundedCochainLifting` as explicit inputs, as in `Langlands.Endoscopy.Cover.Torus`. It asserts `TorusCoverAt` and specifies a simultaneous choice of the character and parameter bijections with the original graph and two further properties. Write $R$ for the finite cover of $T(F)$, $r$ for its projection, $s$ for the two-cocycle representing its defining character, and $\theta_c$ for the genuine character attached to a continuous cochain $c$ with negative differential $s$.

1. The image of $c$ lies in a compact subset of the analytic dual torus if and only if $|\theta_c(p)|=1$ for every $p\in R$.
2. For every ordinary one-cocycle $z$, `twistCochain c z` is the pointwise product $cz$ and $\theta_{cz}(p)=\theta_c(p)L(z)(r(p))$. Here $L$ is the supplied ordinary correspondence.

These compatibilities express the multiplicative character formula of Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, §2.2 Proposition 2.2.2 and Corollary 2.2.4(3)–(4), pp. 12–14, with the unitary criterion of Appendix B, Lemma B.1, pp. 73–74. The proof of Proposition 2.9.3 on p. 43 uses both properties for real tori. The complex lifting assertion is the trivial Galois case of Lemma 2.2.1. Source `kaletha-covers-2209-14357-v2`, SHA-256 `0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`.
