# Absolute scalars for the corrected twisted products

`NormalizationStatement` compares the coefficient formed with the KS fourth factor to `Transfer.coefficient`, identifies when it satisfies the relative ratios and support of `IsRaw`, and gives a criterion for equality of two absolute normalizations. On a match the two corrected Whittaker products with a supplied epsilon factor multiply to the square of that epsilon factor times the square of the KS fourth factor.

## Changing the fourth factor

Work over a nonarchimedean local field $F$ of characteristic zero with norm data $N$ and auxiliary data $E$ as in [Fourth](Fourth.md). Assume that the source is connected reductive and its twist has finite geometric outer order. Write $u=|N.\mathrm{det}|_F^{1/2}$, viewed as the complex unit `twistUnit N`. Let $b$ be a complex unit on each matching pair and $e$ a complex unit independent of the pair. On a regular pair $(\delta,p)$, `ksCoefficient` is

$$
  e\,\widetilde b(\delta,p)\,\mathrm{ksFourth}(N,E,\delta,p),
$$

where the tilde denotes extension by zero. Since `Transfer.deltaIV` includes the multiplier $u$, the corresponding `Transfer.coefficient` has scalar $e/u$. This comparison leaves the measures unchanged. The support and ratios of [IsRaw](Raw.md) for relative terms $R$ and convention $n$ hold exactly when $b$ satisfies [IsAbsolute](Absolute.md) for $R,n$. Two choices $(b,e)$ and $(b',e')$ give the same full coefficient exactly when $e b(x)=e' b'(x)$ at every match. This test includes the empty locus.

## The two products

`whittakerProduct` takes the evaluated terms $I=\Delta_I^{\rm new}$, $II=\Delta_{II}$, $III=\Delta_{III}$ as [FactorTerms](../Transfer/Conventions.md), and takes $\varepsilon$ as an input. With $IV=\mathrm{ksFourth}$, the two values on a match are

$$
 \Delta'_\lambda=\varepsilon\,(I\,III)^{-1}II\,IV,
 \qquad \Delta_D^\lambda=\varepsilon\,I\,II^{-1}III\,IV.
$$

Their product is $(\varepsilon\,IV)^2$. Taking $\varepsilon=1$ gives the corresponding formulas without the Whittaker scalar. For the Whittaker normalization of a quasi-split group with a twist preserving the chosen rational splitting, KS use the same $\varepsilon_L(V,\psi)$ in both expressions. In particular the scalar contributes its square even if that square is $-1$. This statement establishes the algebraic conversion for arbitrary supplied terms and scalar. It does not construct those terms from a splitting, evaluate the local constant or assert independence from representatives of the Whittaker datum.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.5 p. 46 for the fourth factor and §5.1 pp. 51–52 for relative ratios and support.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§5.3–5.5 pp. 13–15, especially (5.5.1) and (5.5.2) and the following explanation of the common epsilon factor.
