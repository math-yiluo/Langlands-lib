# The E-group of a real torus

`Langlands.Endoscopy.Cover.RealEGroupStatement` is the E-group assertion in Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, Proposition 2.9.3, pp. 43–44, using the twisted product (2.2.2). The comparison is with Adams and Vogan, *L-Groups, Projective Representations, and the Langlands Classification*, Amer. J. Math. **114** (1992), Definition 5.9 and (a)–(b), pp. 72–73.

Write $\Gamma=\{1,\sigma\}$ with the discrete topology, $M$ for the integral module (the cocharacters in the torus application), and $D=\operatorname{Hom}(M,\mathbb C^\times)$ with its evaluation topology. For a finite-order character $\chi$ of the pseudo-fundamental group and its representing cocycle $t$, restrict $\chi$ along `realEmbedding` and then pull back to $M$. This gives the type $z$ in $D$ by `realType`. It is fixed by $\sigma$ and equals $t(\sigma,\sigma)$.

`IsRealEGroup` specifies a topologically exact extension of $\Gamma$ by $D$ and a lift $\delta$ of $\sigma$. Conjugation by the lift acts on $D$ through $\sigma$, and $\delta^2=i(z)$ where $i$ includes $D$ in the extension. Exactness gives the index two condition and makes the topology on each coset the translate of the given topology on $D$.

The twisted L-group `TorusLGroup t` with distinguished lift $(1,\sigma)$ is an E-group of type $z$. For every other such E-group there is a unique isomorphism of topological groups from this one fixing both ends of the extension and sending $(1,\sigma)$ to the distinguished lift. Thus the parameter target retains the specified section of Definition 5.9. This statement addresses the dual groups only.
