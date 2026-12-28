# Half squared coroot lengths as equivariant units

In the proof of Lemma D.3.1 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin (arXiv:2410.13504v3, Appendix D.3, pp. 186–187), the change of splitting involves $b_\alpha=\beta(X_\alpha,X_{-\alpha})$ for a pair normalized by $[X_\alpha,X_{-\alpha}]=H_\alpha$. `RootLengthUnitsStatement` derives the properties of these scalars needed in the comparison over a split maximal torus. The derivation uses invariance, nondegeneracy, and the bracket on opposite root spaces.

Let $K/F$ be a field extension with $K$ of characteristic zero. Fix a connected reductive group over $K$, a split maximal torus with root datum $D$, and a finite set $R$ of its roots closed under negation and the given Galois action on characters. Suppose the geometric Lie algebra has a symmetric invariant bilinear form $\beta$ separating on the left. For every $\sigma\in\operatorname{Aut}_F K$ take an additive automorphism $\tau_\sigma$ preserving the bracket, carrying each weight space in $R$ into its translate, and satisfying $\beta(\tau_\sigma x,\tau_\sigma y)=\sigma(\beta(x,y))$.

There is a unit-valued function $b$ on the character lattice such that on $R$
$$
 b_\alpha=\tfrac12\beta(H_\alpha,H_\alpha),\qquad
 b_{-\alpha}=b_\alpha,\qquad b_{\sigma\alpha}=\sigma(b_\alpha).
$$
Every normalized pair on these roots gives this same value of $b_\alpha$. Values off the chosen root set are unconstrained. This calculation concerns one geometric torus and does not compare different torus embeddings.
