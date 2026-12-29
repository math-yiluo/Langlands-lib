# Discriminant bounds from the stable recursion

In `Langlands.Stabilization.Local.Archimedean`, `discriminantBound` proves
[`DiscriminantBoundStatement`](DiscriminantBound.md) by pairing the estimate
`boundTransfer` with the induction `stableBound`. The key is to put all terms
of the recursion under one power of the same discriminant, choosing that power
before choosing the stable function.

## Enlarging the root set and the exponent

Write \(D_F(X)=\prod_{\alpha\in F}\|\alpha(X)\|\) for `rootDiscriminant F X`.
It is nonnegative by `rootDiscriminant_nonneg`. To prove
`exists_rootDiscriminant_le`, choose \(r\) bounding \(\|X\|\) on \(u\).
Finite dimensionality makes every real-linear form \(\alpha:E\to\mathbb C\)
continuous. The operator norm estimate gives
\[
 D_F(X)\le \prod_{\alpha\in F}\bigl(\|\alpha\|_{\mathrm{op}}\max(r,0)\bigr)
 \qquad (X\in u).
\]

Suppose \(F\subseteq R\), \(M\le N\) and \(\|\varphi(X)\|D_F(X)^M\le C\)
on \(u\cap\mathrm{reg}\). Choose nonnegative upper bounds \(P,B\) on \(u\)
for \(D_{R\setminus F},D_R\), respectively. In `IsBoundedWithExponent.mono`,
`Finset.prod_sdiff` factors \(D_R\) as \(D_F D_{R\setminus F}\). Splitting the
exponent as \(M+(N-M)\) then gives, on the same intersection,
\[
 \|\varphi(X)\|D_R(X)^N
 = \bigl(\|\varphi(X)\|D_F(X)^M\bigr)D_{R\setminus F}(X)^M D_R(X)^{N-M}
 \le \max(C,0)P^M B^{N-M}.
\]
This calculation requires no division, so the multiplicative estimate holds
even if a root vanishes on `reg`.

## One step of the recursion

For any \(N\) dominating the given exponents, `boundTransfer` applies the
preceding lemma to the base term with \(F=R\) and to each \(\varphi_i\) with
\(F=R_i\). Let \(c_b,C_i\) be the resulting bounds after multiplication by
\(D_R^N\), and let \(T_i\) bound \(\|\tau_i\|\) on \(u\). For
\(\psi=b-\sum_i a_i\tau_i\varphi_i\) on \(u\cap\mathrm{reg}\), the triangle
inequality for subtraction and finite sums, followed by distribution of the
nonnegative power over the sum, gives
\[
 \|\psi(X)\|D_R(X)^N
 \le \|b(X)\|D_R(X)^N + \sum_i \|a_i\|\|\tau_i(X)\|
          \bigl(\|\varphi_i(X)\|D_R(X)^N\bigr)
 \le c_b + \sum_i \|a_i\|\max(T_i,0) C_i.
\]

## Uniformity in the stable family

`stableBound` uses well-founded induction along `S.smaller`. At each group
\(H\) the claim quantifies over all operators, so the induction hypothesis
applies at every transferred operator \(U'_i\). For fixed \(H,U\),
`S.recursion H U` supplies the finite list of pairs \((H'_i,U'_i)\), root
inclusions, coefficients and bounded factors. The weighted hypothesis gives
an exponent \(N_0\) at \((H,U)\), and induction gives an exponent \(N_i\)
for each smaller stable family. Set
\[
 N=\max\left(N_0,\sup_{i\in\mathrm{Fin}\,n} N_i\right).
\]
`Finset.le_sup` gives each required inequality, and the empty supremum in
\(\mathbb N\) is zero. Only now does the proof take a function in `S.stable H U`
and obtain its base and correction functions from the recursion. Their family
bounds supply the hypotheses of `boundTransfer`. Hence the bound's constant
may depend on the function while \(N\) works for the entire family.

## Relation to the source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.3.2 (4) and IX.3.3, printed pp. 1021–1023
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
The weighted hypothesis includes the extension of IX.3.2 (4) to the term
\(\partial_U\Lambda\) used on p. 1023. `StableRecursion` supplies the data
and identity of IX.3.3 (1). The proof establishes the deduction of the stable
bound from these inputs, with root inclusion accounting for the discriminant
comparison on p. 1023.
