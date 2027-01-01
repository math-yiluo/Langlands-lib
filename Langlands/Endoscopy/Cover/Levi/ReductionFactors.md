# Signed coordinates of the Weil cochain

`ReductionFactorsStatement` is a derived lemma for the cochain comparison
in T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. **148** (2026), Proposition 5.4.6(2), pp. 1268–1273
(`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).
It separates the individual scalar factors in Definition 3.4.5. The
coordinate statement below is a reformulation useful for comparing two
sets of indices. It allows noninjective labels, as in Remark 5.4.2.

Let $p$ be the desired gauge, $C$ any Weil choice and $χ$ any χ-data.
Write $w^{-1}a$ for the action via $q$. `IsChiFactors` describes scalars
$c_w(a)$ with $c_w(-a)=c_w(a)^{-1}$. On the stabilizer of $a$ their value
is $χ_a(\operatorname{art}_{W_a}(w))$. For $b=w^{-1}a$ and $d=v^{-1}b$,

$$c_{wv}(a)=c_w(a)c_v(b)(-1)^{[p(a)\ne p(b)][p(b)\ne p(d)]}.$$

`factorPoint` evaluates the scalars on the labels, taking each positive
index once. The assertion is that the scalars can be chosen so that this
product is precisely `C.chiParameter art p χ w` for every $w$.

The formula comes from the nested coset cocycles in `WeilChoice.product`.
In the choice gauge, the indices $t^{-1}a$ for the orbit representatives
$a$ and right transversals $t$ are exactly its positives. Extend their
factors to the negatives by inversion. Two successive exchanges of a
pair give the extra minus sign by the quadratic transfer law, as in
`chiSection_mul` in `TransferFactor.ChiCochainCoboundaryProof`. At a fixed
index the outer coset cocycle is $twt^{-1}$ and conjugation compatibility
recovers the stabilizer value. The sign in `gaugeChange` for the requested
positive member of each pair converts the two successive sign tests to
those for $p$. It is trivial when $w$ fixes the index. Changing the member
used to evaluate a factor inverts the scalar and negates the label, keeping
the evaluation unchanged. These observations explain the coordinate form
without any inference from equality of products to equality of factors.
