# Supercuspidal occurrence in one summand of a Levi Aubert operator

`Langlands.Endoscopy.CoTempered.AubertLevi.CuspidalTermStatement` isolates a
support calculation for the Levi side of Jacquet compatibility. In the
application to AGIKMS, *Local intertwining relations and co-tempered A-packets
of classical groups*, arXiv:2410.13504v3, Lemma 7.2.3 and Lemma C.2.3, the
ambient group here is itself a Levi.

Let $E$ have local field data and $n>0$. Let $G$ be a locally compact
nonarchimedean group with a topological group isomorphism
$e:G\simeq\mathrm{GL}_n(E)\times H$, where $H$ is a Hausdorff, locally
compact, totally disconnected topological group. Write $j(a)=e^{-1}(a,1)$
for `first e`. Let $P=M\ltimes U$ in $G$ with $U$ closed and its conjugation
modulus trivial on $U$ (`IsUnimodularModulus`).

* `SplitsBlock e U` says that $U$ contains the image under $j$ of some GL
  conjugate of the unipotent radical of a **proper** standard block parabolic.
* `BlockCondition e P U` requires either $j(\mathrm{GL}_n(E))\subseteq P$
  or `SplitsBlock e U`.

Assume `BlockCondition`. Let $X$ be an irreducible admissible smooth complex
representation of $G$ and $\rho$ an irreducible supercuspidal smooth complex
representation of $\mathrm{GL}_n(E)$. Assume the normalized term
$i_P^G r_P^G X$ is admissible. If $\rho$ is a quotient of a subrepresentation
of $(i_P^G r_P^G X)\circ j$, then `SplitsBlock e U` is false and there is an
irreducible admissible smooth complex representation $\sigma$ of $H$ such that
$X\simeq (\rho\boxtimes\sigma)\circ e$.

This internal statement concerns a single term before alternating summation.
Its rationale is the GL cuspidal constituent theorem on open fixed vectors
of $H$, followed by evaluation of induced functions. Under the block condition
such an evaluation either factors through vanishing proper GL coinvariants or
lands in a GL quotient of $X$ because the normalizations cancel. Two-factor
factorization of admissible irreducibles then identifies the remaining factor.
The statement makes no assertion about multiplicities or a duality on $H$.
