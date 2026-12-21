# Corrected relative products and normalization on the matching locus

`AbsoluteStatement` gives the algebraic criterion for absolute normalization of both corrected KS products over a nonarchimedean local field of characteristic zero. For supplied splitting classes, root products and paired cycles on a set of matches, either product admits an absolute factor exactly when the third term is transitive. At any reference match one can prescribe the value arbitrarily in $\mathbb C^\times$, obtaining a unique factor.

## Evaluations

Let $X$ index matching pairs, for example `N.Pairs E` of [Matching](../Transfer/Matching.md). At $x\in X$, `SplittingTerm` takes a torus $T$, an element of the fixed dual and a class in $H^1(F,T)$. Its `value` is the unique Tate–Nakayama value of [Invariant](../TransferFactor/Invariant.md). The intended inputs are the fixed connected torus, $s_{T,\theta}$ and the **twisted** splitting invariant of KS (2012) §3.4. The first conjunct specifies the pairing at the chosen value $I(x)$.

`RelativeTerms` uses the [Bifactor](../SimultaneousTransfer/Bifactor.md) data format for two more evaluations. Write $B(x)$ for the root product `II` and $C(x,y)$ for `III`, the direct pairing of the geometric and dual cycles attached to $(x,y)$. Here the cycles encode **only** the third term of KS (1999) §4.4. Thus `data.relative` evaluates $B(x)B(y)^{-1} C(x,y)^{-1}$ and the splitting contribution enters separately. In particular no one-variable description of $C$ is assumed.

## Signs and normalization

With $i=I(x)/I(y)$ and $b=B(x)/B(y)$ the two values of `relative` are

$$
 r'(x,y)=(i C(x,y))^{-1} b,\qquad r_D(x,y)= i b^{-1} C(x,y).
$$

The second conjunct identifies $r'$ with `data.relative` times $i^{-1}$ and $r_D$ with the inverse of $r'$. `IsAbsolute R n Δ` requires $\Delta(x)/\Delta(y)=r_n(x,y)$ for all $x,y$. It makes sense on the empty locus too. For either convention this condition has a solution exactly when `R.data.Transitive` holds, i.e. $C(x,y)^{-1}C(y,z)^{-1}=C(x,z)^{-1}$. Restoring any nonzero discriminant function $d$ gives the equivalent ratio equation for $\Delta d$ with `rawRelative` equal to $r_n(x,y)d(x)/d(y)$. The discriminant receives the same exponent in both conventions.

Under transitivity, fix $o\in X$. Substituting $x\mapsto C(x,o)$ for the third term in the [one-variable products](../Transfer/Conventions.md) gives an absolute factor. Every solution is a unique constant multiple of that product. This yields the prescription of a base value as in KS (1999) (5.1.1).

The criterion isolates normalization from the geometric constructions. It does not construct the splitting class, root data, complexes, cycles or discriminants from an endoscopic datum, establish transitivity for those cycles, or extend the factor by zero off the matching locus.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 37–38 for the genuinely relative pairing, §5.1 p. 51 (5.1.1) and Lemma 5.1.A for normalization and the reduction to transitivity of the third term.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §3.4 p. 7 for the improved first term and §§5.2–5.4 pp. 13–14 including (5.4.1) for the corrections to the product.
