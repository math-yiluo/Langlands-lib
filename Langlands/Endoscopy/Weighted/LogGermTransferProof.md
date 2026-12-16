# Transfer of logarithmic germs on split tori

`Langlands.Endoscopy.Weighted.LogGerm.logGermTransfer` proves
[`LogGermTransferStatement`](LogGerm.md). The proof introduces the four
conjuncts in order, using the following theorems at the same universe level
for the characteristic-zero nonarchimedean local field $F$.

1. [`unitPowerNorm`](UnitPowerNormProof.md) gives both identities near one
   for $m>0$ with $|m|_F=1$,
   \[
   |x^m-x^{-m}|_F=|x-x^{-1}|_F,\qquad |x^m-1|_F=|x-1|_F.
   \]
   In both factorizations the geometric sum tends to $m$, so its absolute
   value is one near the identity.
2. [`logPullback`](LogPullbackProof.md) applies the first identity to the
   logarithmic factors and the second to show that points in general
   position stay in general position near one. For a continuous homomorphism
   $\xi$ satisfying `RootPullback`, permitted monomials therefore pull back
   to the corresponding monomials near one. Passing to the full span and
   the positive-length span preserves logarithmic germs and each specified
   constant term, respectively.
3. [`errorPullback`](LogGerm/ErrorPullbackProof.md) uses continuity, the two
   `IsRadius` hypotheses and `Controls`. On each source domain near one,
   the target estimate pulls back to
   \[
   \|f(\xi(a))\|\le C d'(\xi(a))^r\le C K^r d(a)^r.
   \]
   The exponent $r>0$ works unchanged across all domain parameters.
4. [`constantExtraction`](ConstantExtractionProof.md) compares two expansions
   on a common torus with `IsRadius`. If the functions agree in general
   position near one, the difference of their logarithmic representatives
   has a power saving with the smaller exponent. `UniqueModuloError` makes
   the representatives agree in general position. `SeparatesConstants`
   then forces their constant terms to coincide.

The hypotheses belong to the individual conjuncts. In particular, the
pullback of a specified constant term requires no uniqueness assumption.
When both pullback results apply to an expansion, the second conjunct
transports its representative and the third transports the error by
composition with $\xi$. The fourth conjunct can then identify the constant
with that of another expansion on the source under its stated hypotheses.
