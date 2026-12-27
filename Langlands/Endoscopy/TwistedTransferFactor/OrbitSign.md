# Signs of an inversion cocycle under local duality

`OrbitSignStatement` computes the Tate–Nakayama value of an inversion cocycle from a family of equivariant cocharacters and scalar arguments. It gives the product of quadratic signs on the symmetric Galois orbits where the dual point evaluates to $-1$. The formula uses the norm condition directly and needs no choice of $\chi$-data.

## Statement

Let $K$ be a separable closure of a nonarchimedean local field $F$. Let $R$ be a finite Galois-stable, negation-stable set of nonzero elements of an additive Galois module whose action has open kernel. A [gauge](../TransferFactor/ADataChangeLattice.md) chooses one of each pair of opposites. For a torus $T$ let $D$ be a [family](../TransferFactor/ADataChangeEvaluation.md) of odd cocharacters $y_x$ and even units $b_x$ in $K^\times$, both Galois equivariant. In particular $b_x$ lies in the units of the field $F_{\pm x}$ of the unordered pair.

Pair the class of the product of $y_x(b_x)$ over the inversion set with a fixed dual point $\kappa$. For each symmetric Galois orbit use the representative $x$ chosen by `Quotient.out`. If $\kappa(y_x)=-1$, include the sign of $b_x$ for $F_x/F_{\pm x}$, equal to $1$ for a norm and $-1$ otherwise by [IsRootNorm](../TransferFactor/Toral.md). Multiply these signs to obtain the pairing. The function `rootSign` encodes that test and is used here only for symmetric roots and units of the pair field.

This generalizes the calculation in the proof of Kottwitz–Shelstad Lemma 3.4.1 by isolating the equivariance and parity used there. In that setting the cocharacters are coroot norms and the units are ratios of $a$-data.

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §3.4 pp. 7–8, norm test and symmetric orbit product in Lemma 3.4.1.
