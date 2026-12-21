# Rational conjugacy classes in the adelic image

`Langlands.Stabilization.Elliptic.rationalImage` proves
[`RationalImageStatement`](RationalImage.md). Let $G$ be an affine group
scheme locally of finite type over the number field $F$. Write
$K=\overline F$, $\mathbb A=\mathbb A_F$ and $B=\mathbb A\otimes_F K$.

The diagonal map $F\to\mathbb A$ is injective by
`AdeleRing.algebraMap_injective`. Tensoring with the flat $F$-module $K$
preserves this injection, so $B$ is nonzero. Apply
[`conjClassesMap_injective_of_isAlgClosed`](../../GroupScheme/GeometricConjugacyInjection.md)
to the inclusion $K\to B$ into the right tensor factor. This gives
injectivity of `fromClosure` on conjugacy classes. The proof only uses
local finite type from the geometric hypotheses on $G$.

Fix a class $z$ in $G(K)$ and an adelic class $a$ in its
[adelic fibre](AdelicFibre.md). If $a$ is the localization of a rational
class, any representative $x\in G(F)$ of that class satisfies
$[x_{\mathbb A}]=a$ by the definition of `localize`.

Conversely, suppose $[x_{\mathbb A}]=a$ for some $x\in G(F)$. Put
$z'=[x_K]$. Localize the rational class of $x$ in the fibre over $z'$.
The defining equality of this localization and the fibre condition on
$a$ give
$$
 \mathrm{fromClosure}(z')
 = \mathrm{fromAdeles}([x_{\mathbb A}])
 = \mathrm{fromAdeles}(a)
 = \mathrm{fromClosure}(z).
$$
Injectivity gives $z'=z$. Thus `rationalClass` places the class of $x$
in the required rational fibre, and its localization equals $a$ by
equality of the underlying adelic classes.

This comparison identifies the rational-point test in Kottwitz,
*Stable trace formula: elliptic singular terms* (1986), Theorem 6.6 on
p. 382 and (9.6.4) on p. 395, with nonemptiness of the fibre counted in
(9.6.2)–(9.6.3) on p. 394. The proof concerns only these indices. It
uses neither the obstruction character nor the formula for the size of
the fibre. The registered source is `kottwitz-1986-elliptic-singular-terms`,
SHA-256 `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`.
