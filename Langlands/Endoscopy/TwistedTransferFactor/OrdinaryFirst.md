# The improved first term at the identity twist

`OrdinaryFirstStatement` specializes the improved first term to the identity twist on a simply connected derived cover and its preimage torus. The $a$-data on the preimage torus induce $a$-data on the original torus. Given a splitting frame, the improved term exists uniquely if and only if the ordinary first factor has a value. For every such term its value satisfies `TransferFactor.IsDeltaIValue`.

## Matching the inputs

Let $A$ be a choice of maximal torus $T$ of $G$ and simply connected derived cover. Write $f:T_{\mathrm{sc}}\to T$ for the map on the preimage torus. For the $a$-data of the frame on $T_{\mathrm{sc}}$, use $a_T(r)=a(f^*r)$ on $T$. For a dual point $s$ of $T$, use `scRestriction` along $f_*$ to obtain the coordinate on $T_{\mathrm{sc}}$. The field is nonarchimedean local of characteristic zero and the splitting field is its algebraic closure.

The statement concerns the first factor before assembling the signed product. The frame, with its rational pinning and transported positive system, is given. The conclusion compares the defining predicates, without asserting uniqueness among all ordinary presentations of the splitting invariant.

## Origin

In the identity case, Galois stability modulo twisted conjugation is fixedness of the dual point itself. The ambient comparison in `CanonicalFirstStatement` therefore gives the ordinary pairing. The identification of roots by `TransferFactor.ScRootPullbackStatement` explains the formula for $a_T$. The ordinary predicate in `Langlands.Endoscopy.TransferFactor.SplittingInvariant` implements Langlands–Shelstad, *On the definition of transfer factors*, §§2.3 and 3.2.

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§2.2 and 3.4, pp. 4–5 and 7, the twisted splitting invariant and its pairing defining the improved first term.
