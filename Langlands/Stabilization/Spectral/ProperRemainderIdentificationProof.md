# Identifying the selected proper remainder

`properRemainderIdentification` proves [the comparison with the regular Mœglin–Waldspurger contributions](ProperRemainderIdentification.md) under `ProperInputs`, `ProperCoefficientStatement` and `StandardAtZeroStatement`. The key is to identify the operators on the fixed induced spaces before compressing them. The equality then holds for every family of transfers and return maps satisfying `ProperFamily.Realizes` and `ProperFamily.Standard` on these models.

## Regularity of the chosen representative

Fix a pair $i=(l,q)$ with Levi $M$ and regular twisted normalizer class $q$. Write $u=d\theta$ for the representative given by `q.val.out`. The proof of `ProperFamily.mwRegular` applies the height criterion in `h.heights` to this rational normalizer element. It suffices to show
\[
  \det(u-1\mid\mathfrak a_M/\mathfrak a_G)\ne 0.
\]
By `LeviDatum.classDet_mk` this determinant is the class determinant at the image of `q.val.out`. That image is `q.val` by `Quotient.out_eq`, so `q.property` gives the nonvanishing. The height criterion thus rules out nonzero fixed classes modulo the **twisted** central heights, as required by `IsMWRegular`.

## Identifying the two maps

Let $P$ be the inducing parabolic at $l$ and $Q$ the transported parabolic at $i$. The assembled transfer $T_i^{(0)}$ from $P$ to $Q$ satisfies the transfer formula by the defining property of `ProperFamily.transfer`. The assembled return map $J_i^{(0)}$ from $Q$ to $P$ is standard at zero by `ProperFamily.terms_standard`.

* `ProperFamily.transfer_unique` specializes `InducedTransferStatement` from `h.transfer` to `R.source` and `R.target`. At the same origin `B.a`, both $T_i$ and $T_i^{(0)}$ realize the prescribed formula. Uniqueness identifies both with the transfer supplied at this origin.
* `ProperFamily.return_unique` uses the compatibility of $Q$ and $P$ supplied by `R.transport`. By `StandardAtZeroStatement`, both $J_i$ and $J_i^{(0)}$ equal the continuous linear map underlying the unique standard operator at zero.

## Equality of the sums

`Fintype.sum_sigma` splits the sum in `ProperTerms.remainder` over pairs into the two finite sums in `ProperFamily.mwSum`. For each $l,q$, the first equality of `ProperCoefficientStatement` at `q.val.out` gives the weight
\[
  w(M)^{-1}\,|\det(u-1\mid\mathfrak a_M/\mathfrak a_G)|^{-1}.
\]
Here $w(M)$ is the order of the rational normalizer quotient. This step needs no comparison with a sum over semistandard Levis.

After substituting the two operator equalities, both summands multiply this weight by `operatorTrace` of the compression of
\[
  \rho_P(f_p)\circ J_i^{(0)}\circ T_i^{(0)}
\]
to the same closed span of selected parts. Both use the character-twisted source action and the normalized test $f_p$ given by `B.test f p`. The summands now agree by definitional equality. In particular, the proof uses the same diagonal sum on both sides and requires neither trace-class estimates nor an interchange with a Fourier integral.
