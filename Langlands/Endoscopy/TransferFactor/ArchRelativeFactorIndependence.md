# Uniqueness of the relative factor at infinity

`Arch.Weil.relativeFactorIndependence` proves
[`RelativeFactorIndependenceStatement`](ArchRelativeStatements.md).
Fix the Weil transfer data, including the rational splittings, and a common
absolute value over a field isomorphic to $\mathbb R$ or $\mathbb C$.
For two pairs with strongly regular $G$-components, any two values of
[`IsRelativeFactorValue`](ArchFactors.md) coincide.

In the quasi-split case the relative factor is the quotient of the two
five-factor products, as in Langlands and Shelstad, *On the definition of
transfer factors* (1987), §3.7, Theorem 3.7.A and its following remark,
pp. 28–29 of `langlands-shelstad-1987-definition-transfer-factors`.
Unpacking two witnesses gives $r=D_1/D_2$ and $r'=D'_1/D'_2$.
[Choice independence](ArchIndependenceReduction.md) gives $D_1=D'_1$
and $D_2=D'_2$ separately. Applying division to these equalities proves
$r=r'$ without any cancellation. The proof compares supplied witnesses
and does not construct a matching pair.
