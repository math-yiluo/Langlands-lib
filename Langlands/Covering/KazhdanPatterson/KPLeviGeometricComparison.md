# Geometric comparison in one Levi

`KPTraceCoverData.leviGeometricComparison` formalizes the class summation in
Mezo, *Comparisons of general linear groups and their metaplectic coverings I*,
§9, Propositions 9.1–9.2, pp. 133–134. The normalization of the relative sum
and the two comparison hypotheses are motivated by part II, §2, Theorem A,
p. 528. The coefficient and orbital identities are explicit inputs here.
This deduction uses no local or global trace formula as an axiom.

Let $M$ be the standard Levi of block shape $B$ in rank $r>1$. Assume the
number field contains a primitive $n$th root of unity, $n>0$, and
`KPMezoAssumptionOne n r c`. Let $a,b$ be complex coefficients on rational
Levi classes, supported on classes primary in every block. Assume
$a(x)=b(x^n)$ on such elements. Write $R$ for the rational lift after block
embedding. The linear orbital weight $I$ is invariant under the diagonal
$\mu_n$ and the covering orbital weight $W$ satisfies `LeviOrbitalWeight`,
meaning inverse coefficient covariance and invariance under conjugation by
the preimage of $M(\mathbb A_K)$. For one chosen block $i$, suppose that
for primary $x$ with $a(x)\ne0$,

$$
\sum_{t\in\mu_n^{\# B},\ t_i=1} I(tx)=W(R(x^n)).
$$

Suppose also that whenever $a(x)I(x)\ne0$ the ambient characteristic
polynomial of $x^n$ occurs on a fixed compact adelic set. Then both class
sums converge absolutely and

$$
\sum_{[x]} a(x)I(x) = n \sum_{[y]} b(y)W(R(y)).
$$

Here is the proof. Conjugation invariance makes `leviClassValue` independent
of the representative. A lift conjugating $R(y)$ to a coefficient multiple
of itself leaves its weight unchanged. At a nonzero weight the coefficient
must be trivial by faithfulness. In particular every lift of a Levi element
centralizing the projection commutes with $R(y)$, since the commutator lies
in the coefficient group. This is `LeviOrbitalWeight.good`.

`summable_of_ambientPowerSupport` supplies convergence on the linear side.
Split the block roots into a common scalar and a tuple with $i$th entry one.
All block translates of a primary $x$ remain primary and have the same
power, so all have coefficient $b(x^n)$. The diagonal invariance of $I$
gives the factor $n$ by `tsum_translate`. The relative sum hypothesis now
gives the comparison on each primary fibre, including the case when the
coefficient vanishes. `hasSum_primaryLevi_of_power` gives the summed
identity. Dividing the scaled covering sum by the nonzero integer $n$
yields its summability.
