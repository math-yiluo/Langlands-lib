# The maximal torus in a quasi-split cover

`Langlands.Endoscopy.Cover.MaximalTorusStatement` gives the lift of Kaletha, *On certain covers of reductive groups*, arXiv:2209.14357v2, Construction 2.7.1, pp. 37–38, in the presentation of Lemma 2.3.2 and Construction 2.3.3. We use the preimage torus in that presentation as the auxiliary torus. This is a derived formulation of the construction. It specifies the ordinary diagram needed from the geometry and constructs the lift for that diagram.

## Ordinary inputs

Use a Borel pair with torus $T$ and write $U=T_{\rm sc}$. The presentation $P$ has middle group $H=G_{\rm sc}(F)\rtimes T(F)$ and kernel $U(F)$. Write $d:S(F)\to G(F)$ for the maximal torus inclusion. As in `QuasiSplit`, $f:X_*(U)\to X_*(T)$ is `scLatticeMap` and $c:X_*(T)\to\pi_1(G)$ is `latticeProjection`. Write $p:X_*(S)\to\pi_1(G)$ for the corresponding projection at $S$. In the theorem the group and torus letters denote groups of points and the modules can be arbitrary Galois modules. We require the central presentation to be topologically exact with continuous torus projection and section, and $T,R,S,H$ to be locally compact Hausdorff topological groups.

`PreimageTorus` records the following ordinary data for $R$, the preimage of $S$ in $H$. The map $r:R\to S$ is an open quotient with kernel the image of $i:U\to R$. There are maps $j:R\to H$ above $dr$ and $t:R\to T$ equal to the torus projection of $j$. Our orientation is $j(i(u))=P.\mathrm{row}.\mathrm{inl}(u^{-1})$, giving $ti=P.\mathrm{torusMap}$. All four maps are continuous. On cocharacters we require

$$X_*(r)X_*(i)=0,\quad X_*(t)X_*(i)=f,\quad c X_*(t)=p X_*(r),\quad cf=0.$$

`TorusInput` supplies `IsOrdinaryTorusLLC` and `BoundedCochainLifting` for each of the four tori, with common $W\to\Gamma$ (Appendix B and Lemma 2.2.1). `PreimageTorus` also requires the ordinary correspondence to be natural for $i,r,t$. These are hypotheses. The theorem does not construct the ordinary preimage diagram from a group scheme.

## The lift

Use the full hypercocycle family of §2.3 on $T$. The inputs concerning $\sigma$ are its projection to $P.\mathrm{torusMap}$, continuity, and the evaluation formula of `IsTorusSplitting` in Construction 2.3.1. Centrality of the presented extension is needed to form its pushout. These are the splitting and central extension appearing in `QuasiSplitAt`.

Let $E$ be this presented extension of $G(F)$. Change its kernel by restriction to central pairs $(z,1)$, the map `barToPseudo`. Change the kernel of $S(F)_\infty$ by `torusKernelHom p`. `MaximalTorusLiftAt` asserts the existence of a unique continuous homomorphism

$$S(F)_\infty^G\longrightarrow G(F)_\infty$$

inducing the identity on the group kernel, identifying the source with the topological pullback over $d$, and satisfying the following formula. On $R(F)_\infty$ take the map to $S(F)_\infty$ induced by $r$, then change kernel and apply the lift. The result equals `preimageLift` followed by the change of kernel of $E$. Explicitly, pair the torus map induced by $t$ (restricted to the full family) with $j$ on points and pass to the quotient by the lifted relation. Uniqueness is relative to this formula. The statement makes no comparison between unrelated ordinary diagrams. `PushLiftAt` is the corresponding general rule for inducing maps of compact pushouts as in Remark 2.7.2.
