# Exterior freeness for the smooth action trace

`Langlands.Ngo.Support.ProperCapFreenessStatement` links the trace in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010), p. 117, §7.4.2, with the pointwise freeness of Proposition 7.5.1,
pp. 122–123. It is a derived step using a cohomological nonvanishing
hypothesis and explicit choices of trivializations.

Let $G$ be a connected smooth proper group of relative dimension $d$ over
an algebraically closed field of positive characteristic different from
$\ell$. Assume the Krull dimension of $G$ is at most $d$, that $G$ admits
an ample line bundle, and that for each ample line bundle some trivialization
of the shifted first Tate twist gives a nonzero $d$th cup power of its first
Chern class. Choose a trivialization $t$ of the Tate source $(d)[2d]$ on $G$.
Let $X$ be proper with an ample line bundle and a trivialization of $(1)[2]$.
Assume $G$ acts on $X$ with finite scheme stabilizers at all rational points.
Equip the total cup ring $R$ of $X$ with the algebra structure given by
`cupScalar` over $F=\overline{\mathbf Q}_\ell$.

Write $p,q$ for the projections of a product $Z$ and $m$ for the action. As
in `CupCapStatement`, the assertion supplies a product square with projections
$p,m$, smoothness and properness of $m$, a trace-compatible Tate comparison,
and the resulting integral $J$ along $m$. For any $F$-space $W$ equipped with
a linear isomorphism $\varphi:W\simeq H_c^{2d-1}(G,F)$, put

$$C(v,x)=J\bigl(p^*\operatorname{compactIncl}(\varphi v)\,q^*x\bigr).$$

Here `compactIncl` uses properness to include the indicated untwisted group in
total cup cohomology. The shift and twist in integration are accounted for by
$t$ and its transport to $Z$. The assertion gives a module structure over
$E=\bigwedge_F W$ extending the existing scalar action, with each generator
$v$ acting by $C(v,-)$. For every such structure, $R$ is free over $E$ and
$C(v,-)$ sends degree $n$ to degree $n-1$ in any `IsCupGrading`.

The reduction uses a trace-dual basis for which the operators are singleton
coefficients of action pullback. This formulation leaves the identification
with a geometric Tate module, the ample nonvanishing theorem, and relative
compatibility of the cap product separate.
