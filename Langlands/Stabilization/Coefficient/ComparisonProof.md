# Proof of the comparison of the MW, Arthur and KS coefficients

`Langlands.Stabilization.Coefficient.mwArthurCoefficient` proves [`MWArthurCoefficientStatement`](Comparison.md). The statement page gives the source conventions for the three coefficients. The proof combines six results in an exact computation in $\mathbb Q$.

* [`fixedCoordinates`](FixedCoordinatesProof.md) gives evaluation coordinates on the fixed centres and $\kappa_G$, with their component orders.
* [`kerOneFacts`](KerOneProof.md) gives finiteness of the localization kernels.
* [`deltaFacts`](DeltaProof.md) rewrites the central factor $\delta$ in two ways.
* [`automorphismIndices`](AutomorphismsProof.md) gives the component orders in the two exact sequences of automorphisms.
* [`arthurDeterminant`](ArthurDeterminantProof.md) expresses the determinant $j$ in terms of $c_\kappa$ and the restriction index $\xi$.
* [`outKernel_eq`](../../Endoscopy/Data/OutProof.md) computes the kernel of $\mathrm{Aut}\to\mathrm{Out}$.

For global data with a reductive ambient model and a diagonal Cartan in $\widehat H$, the private theorem `comparison_of` derives the comparison from these six results taken as hypotheses. `mwArthurCoefficient` applies it to the six theorems.

## Notation

As on the [factor page](Global.md#factors), write $Z$, $Z'$ for the matrix centres, $Z_1=Z\cap\widehat H$, $U=Z^\Gamma$, $V=(Z')^\Gamma$, $A=\operatorname{Aut}_{\widehat G}(H)$, $O$ for the outer image and $c(\cdot)$ for component orders. Write $c_\kappa=c(\kappa_G)$ and $\xi$ for the index of the image of `kappaRestriction`. Let $r(Z)$ and $r(Z')$ be the orders of the localization kernels, so $k=r(Z')/r(Z)$.

Put $R=\widehat H U^0$, $B=\widehat H U$ and $K=\ker(A\to O)$ (`D.outKernel`). The indices in the comparison are $b=[V:U\cap V]$ (`barredCentreOrder`), $\bar a=[A:A\cap B]$ (`barredAutOrder`) and $q=[K:K\cap B]$ (`centralDefect`). We write $i$, $\iota$ and $\iota_{\rm KS}$ for the MW, Arthur and Kottwitz–Shelstad coefficients respectively.

## Positivity

The fixed-coordinate result gives $c(U)$, $c(V)$, $c_\kappa>0$. The central index result gives $c(U^0\cap Z')$, $b$, $[B:R]>0$, and the automorphism result gives $\bar a$, $q>0$ and finiteness of $O$, hence $|O|>0$. The determinant result gives $\xi>0$ and $j>0$. Finiteness of the localization kernels, together with the trivial class, gives $r(Z),r(Z')>0$, hence $k>0$. Arthur's coefficient $\iota=c_\kappa^{-1}kb^{-1}|O|^{-1}$ is then positive by its definition.

## The four identities

1. *MW.* By definition $i=j^{-1}c(A/\widehat H)^{-1}k\delta$. The automorphism result gives $c(A/\widehat H)=[B:R]\,\bar a$, and the central index result gives $\delta=[B:R]/b$. The index $[B:R]$ cancels and $i=j^{-1}\bar a^{-1}kb^{-1}>0$.
2. *KS.* The automorphism result also gives $c(A/\widehat H)=c\big((Z/Z_1)^\Gamma\big)|O|$. By definition $\delta=c(U)c(V)^{-1}c(U^0\cap Z')$ and $\tau_1(G)=c_0(M_G)/r(Z)$, $\tau_1(H)=c_0(M_H)/r(Z')$, where $c_0(M)$ is the number of components of the group $\operatorname{Hom}(M,\mathbb C^\times)^\Gamma$ of fixed characters (`Components`) of the character module $M$ of each centre. The fixed-coordinate result identifies $c(U)=c_0(M_G)$ and $c(V)=c_0(M_H)$. After these substitutions both $\iota_{\rm KS}=\tau_1(G)c((Z/Z_1)^\Gamma)^{-1}c(U^0\cap Z')|O|^{-1}\tau_1(H)^{-1}$ and $j\,i$ are the same product of nonzero rational factors, so $\iota_{\rm KS}=j\,i$. In particular $\iota_{\rm KS}>0$.
3. *Arthur.* The automorphism result gives $\bar a=q|O|$ and the determinant result gives $j=c_\kappa\xi$. Substituting into the first identity gives $i=\xi^{-1}q^{-1}\,c_\kappa^{-1}kb^{-1}|O|^{-1}$, that is $\iota=\xi q\,i$.
4. *Change of normalization.* From the two previous identities, $q\,\iota_{\rm KS}=q\,c_\kappa\xi\,i=c_\kappa\,\iota$.

## The criterion for equality

Since $i>0$ and $\iota=\xi q\,i$, the equality $i=\iota$ holds exactly when $\xi q=1$ in $\mathbb Q$, hence in $\mathbb N$, that is when $\xi=1$ and $q=1$. A subgroup has index one exactly when it is the whole group, and the range of a homomorphism is the whole group exactly when the homomorphism is surjective. So $\xi=1$ exactly when restriction is surjective.

## A Galois-fixed centre

Suppose $U=Z$. The kernel theorem gives $K=\widehat H(Z\cap A)\le\widehat HZ=B$, so $q=1$. Under any of the three integral hypotheses on $\theta$ (identity, injective $\theta-1$, or the splitting $\ker(\theta-1)+X_{\rm mov}=X$), the determinant result gives surjectivity of restriction, so $i=\iota$ by the criterion. It also gives $j=c_\kappa$. Then $\iota=i=j^{-1}\iota_{\rm KS}=c_\kappa^{-1}\iota_{\rm KS}$ by the second identity.

The Galois hypothesis alone gives $q=1$ but leaves the factor $\xi$ in $\iota=\xi i$. The [statement page](Comparison.md) illustrates this distinction with the exchange action on a split two-dimensional torus.
