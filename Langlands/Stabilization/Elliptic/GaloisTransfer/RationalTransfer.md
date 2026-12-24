# Rational transfer and descent of strongly regular representatives

The two inputs to the assignment in Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §6.10(b), p. 384, are rational transfer and [descent of representatives](../RationalTransfer.md). The [assignment](RegularTransfer.md) uses `StrongRepresentative`, its geometric class `StrongRepresentative.stable`, `AdmissibleVia` and `HasStrongImage`. Here $\bar F$ is `AlgebraicClosure F`.

## Descent of representatives

`StrongRepresentativeDescentStatement` concerns two strongly regular elliptic representatives $t\in T(F)$ and $t'\in T'(F)$ of a group $G$ over a number field. Each torus is the full centralizer of its section. If $t$ and $t'$ are conjugate in $G(\bar F)$, the statement gives an isomorphism $f:T\to T'$ over $F$ with $f(t)=t'$ and a point $g\in G(\bar F)$ whose inner automorphism restricts to $f$ over $\bar F$ (`Choice.IsConjugationComparison`).

This is the standard description of stable conjugacy for strongly regular elements; see Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. 49 (1982), §3. Let $g t g^{-1}=t'$. Then $\operatorname{Ad}(g)$ maps the centralizer $T_{\bar F}$ of $t$ onto the centralizer $T'_{\bar F}$ of $t'$. For $\sigma$ in the Galois group, $\sigma(g)^{-1}g$ centralizes $t$, so it lies in $T(\bar F)$. Since $T$ is commutative, $\operatorname{Ad}(g)|_T$ commutes with the Galois action and descends to $F$.

## Existence of a rational transfer

`RationalTransferExistenceStatement` is the existence part of §6.10(b). Its setting is a quasi-split group $G$ over a number field, with a `DualModel` and with simply connected derived subgroup for every `Choice`. Let $t_H\in T_H(F)$ be a representative for an elliptic triple, with strongly regular image in the sense of `HasStrongImage`. The statement gives a representative $t\in T(F)$ of $G$, an isomorphism $f:T_H\to T$ over $F$ with $f(t_H)=t$, and $x$ such that `AdmissibleVia` holds for the base change of $f$ to $\bar F$ and $x$.

In the source, the element $\gamma_0$ of §6.10(b) exists by Kottwitz (1982), Theorem 4.4. For semisimple classes this is Theorem 4.1: if $G$ is quasi-split and $G_{\mathrm{der}}$ is simply connected, every semisimple conjugacy class of $G(\bar F)$ defined over $F$ meets $G(F)$. Three further steps are needed. The geometric class of the image of $t_H$ is Galois stable, since admissible isomorphisms differ by geometric conjugation (`DualModel.compare`). The centralizer of a rational point in this class is a maximal $F$-torus, elliptic because $T_H$ is elliptic in $H$ and the triple is elliptic. An admissible isomorphism to that torus descends to $F$.

## The reduction

`RegularTransferReductionStatement` asserts that these two statements together imply `RegularTransferStatement`. Mathematically, the first input applied to the chosen representative of an endoscopic class gives a rational transfer, and the second moves it to the chosen representative `StrongClass.rep` of its stable class. The uniqueness of the pair and the conditions on the element $\kappa$ need no further input. They follow from `DualModel.compare`, the axioms of `IsDualEmbedding` and the local triviality conditions of `GaloisEllipticDatum`. They use one lift of each Galois element in the extension of the triple (`GaloisEllipticTriple.exists_lift_embed`), never a section over the Galois group.
