# Absolute twisted factors with discriminants and extension by zero

`RawStatement` identifies the full raw factors on regular pairs with the solutions of the corrected quotient equations on the matching locus. The identification uses the quotient of the two square roots of discriminants and extension by zero. For either corrected sign convention, existence is equivalent to transitivity of the supplied relative third term. On a nonempty locus a prescribed nonzero value at one match determines the factor uniquely. On an empty locus zero is the unique factor.

## Domain and discriminants

Work over a nonarchimedean local field $F$ of characteristic zero. The source is a connected reductive group $G$ with automorphism $\alpha$ of finite geometric outer order. The given [norm data](../SimultaneousTransfer/GeometricNorm.md) $N$ and [auxiliary group](../SimultaneousTransfer/Auxiliary.md) $E$ determine the [matching locus](../SimultaneousTransfer/MatchingRows.md) `N.Pairs E`. It consists of an upstairs regular point $\gamma_1$ whose projection is strongly ambient regular and a regular source point $\delta$ related to that projection. The auxiliary automorphisms are geometrically inner, allowing in particular the identity automorphisms of KS §4.5.

`discriminant` is the restriction of [Transfer.deltaIV](../Transfer/Matching.md) to this locus as a complex unit. The numerator is the square root of the normalized absolute value of the determinant of $1-\operatorname{Ad}(\delta)\alpha$ on the Lie algebra modulo the fixed subspace. The denominator uses the downstairs differential at the projection of $\gamma_1$. In the notation of [Fourth](Fourth.md), this quotient is $|N.\mathrm{det}|_F^{1/2}$ times `ksFourth`. KS §4.5 removes the entire Lie algebra of the ambient torus on the source. Only the fixed subspace is removed here. The sign reversal in the determinant has no effect on its absolute value. The statement asserts nonvanishing on all regular pairs.

## Two equivalent descriptions

`IsRaw` requires a complex-valued function to be nonzero exactly on matches, with its ratio at any two matches given by [rawRelative](Absolute.md) using this discriminant. For $b$ a function into $\mathbb C^\times$ on matches and $e\in\mathbb C^\times$, [Transfer.coefficient](../Transfer/Conventions.md) is the zero extension of

$$
 e\,b(\gamma_1,\delta)\,\mathrm{Transfer.deltaIV}(\gamma_1,\delta).
$$

This is a raw factor exactly when $b$ satisfies `IsAbsolute`. Conversely, fixing $e=1$ gives a unique such $b$ for each raw factor. The common multiplier $|N.\mathrm{det}|_F^{1/2}$ cancels in the ratio equations. To prescribe an absolute scalar $e_{\mathrm{KS}}$ multiplying $b$ times `ksFourth`, use $e=e_{\mathrm{KS}}/|N.\mathrm{det}|_F^{1/2}$ in `Transfer.coefficient`. Under transitivity one may instead fix $b$ to be the product using any reference match, in which case $e$ is unique. These assertions concern the supplied norm and relative data. They do not construct those inputs or assert a transfer identity for test functions.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.5 p. 46 for the determinant quotient and §5.1 p. 51 (5.1.1) and Lemma 5.1.A for normalization and zero extension.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§5.3–5.4 pp. 13–14 for the common exponent of the discriminant in the corrected products.
