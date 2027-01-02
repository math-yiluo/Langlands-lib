# Geometric normalizer generators on the simply connected derived cover

`Langlands.Endoscopy.Weighted.Facet.facetCoverGenerators` proves `FacetCoverGeneratorsStatement`. Fix a chart, the supplied simply connected derived cover $J\xrightarrow{\pi}H\xrightarrow{d}G$, and the supplied integral basis of the coroot span. Put $K=F^{\mathrm{sep}}$. The proof constructs the generators and verifies the two semilinear identities on $J(K)$.

## Choice of generators

[FacetCoverRootPairs](FacetCoverRootPairs.md) gives a torus parametrization and homomorphisms $\rho_a\colon \mathrm{SL}_2(K)\to J(K)$ whose projections have the chart's chosen root vectors. For $D(v)=\operatorname{diag}(v,v^{-1})$ and $N=y(-1)x(1)y(-1)$, where $x,y$ are the upper and lower unipotents, use

$$\operatorname{cor}_a(v)=\rho_a(D(v)),\qquad \operatorname{lift}_a=\rho_a(N).$$

The coordinate, projection, root-lift and square formulas follow from that construction. [FacetCoverGeneration](FacetCoverGeneration.md) supplies the factorization of a normalizing point as a torus element times a word in these representatives.

## Lifting the semilinear identity

Let $z\in J(K)$ and write $\bar z$ for its image in $G(K)$. Apply [FacetCoverLineTransport](FacetCoverLineTransport.md) to $\operatorname{Int}(\bar z)\sigma$. Only containment of the chart torus points and the stated effect on the root vector are needed here. The transported weight is determined by the nonzero derivative, so the additional character and coroot compatibilities in the statement need no separate invocation.

Compare two homomorphisms on $\mathrm{SL}_2(K)$,

$$A\longmapsto z\,\sigma(\rho_a(A))\,z^{-1},\qquad
A\longmapsto \rho_b\bigl(\operatorname{conjDiag}(c)(\sigma(A))\bigr),$$

where Galois acts entrywise on the matrix and `conjDiag` is conjugation by $\operatorname{diag}(c,1)$. The two projected maps agree on upper and lower unipotents by the positive and negative parameter formulas. The binary presentation's `hom_ext` gives equality of the projections on all matrices.

The kernel of the composite projection is central, so the two homomorphisms agree on the commutator subgroup by `SL2CentralExtension.eq_on_commutator_of_centralDifference`. The infinite field $K$ contains an element outside $\{0,1,-1\}$. Its square differs from one, giving perfectness by `Matrix.SL2.commutator_eq_top`. Thus the homomorphisms agree everywhere. Finally $\sigma(N)=N$, conjugation by $\operatorname{diag}(c,1)$ sends $N$ to $D(c)N$, and that conjugation fixes every $D(v)$. Evaluating the equality at these matrices proves both required identities, including in characteristic two.
