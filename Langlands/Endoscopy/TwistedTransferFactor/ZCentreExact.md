# Exactness on the complex dual centres of a z-extension

`Langlands.Endoscopy.TwistedTransferFactor.ZCentreExactStatement` asserts that dualizing the fundamental groups in a z-extension gives a short exact sequence of topological groups of complex points. The inclusion is a closed embedding and the surjection is an open quotient map.

## Maps and topology

Let $1\to Z\xrightarrow{i}H_1\xrightarrow{p}H\to 1$ be a z-extension of group schemes over a field $F$. Compute the algebraic fundamental groups over a separable closure $E$. Write $D(M)=\operatorname{Hom}(M,\mathbf C^\times)$ with the topology of pointwise evaluation. The sequence is

$$
1\longrightarrow D(\pi_1(H))\xrightarrow{D(p_*)}D(\pi_1(H_1))
 \xrightarrow{D(i_*)}D(\pi_1(Z))\longrightarrow 1.
$$

The homomorphisms are precomposition with the actual maps on fundamental groups, given by `CentreLattice.projection` and `CentreLattice.inclusion`. The image of the first is the entire kernel of the second, even if $\pi_1(H)$ has torsion.

In the character module description, these groups model $Z(\widehat H)$, $Z(\widehat H_1)$ and $\widehat Z$. This isolates the central part of the dual sequence used in constructing z-pairs. Extending to the full dual groups also requires their noncentral structure.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §2.2 pp. 21–23, the dual exact sequence and its use in the construction of z-pairs. The assertion on the topology of the centre sequence is derived by applying complex character duality to central-torus exactness on fundamental groups.
