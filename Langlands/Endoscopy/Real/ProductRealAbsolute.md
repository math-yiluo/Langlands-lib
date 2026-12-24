# Absolute coefficients of the oriented class sum

Let $F$ be a frame with linearly independent forms on a compact Cartan whose Cartan subgroup is connected. Assume the orthogonal section $\varphi$ matches the discrete real sum with the specified weights. For an oriented exponent $a$ put $\lambda_a=F.\mathrm{weightForm}(a)$. The function `orientedSign` is
$$
s(a)=(-1)^{(\dim\mathfrak p-\dim\mathfrak a)/2}
      (-1)^{|Q(\lambda_a)\setminus P|},
$$
with the dimensions and positive system of `ProductRealSignedSeries`. In particular the chamber $Q(\lambda_a)$ is determined by the positive pairings on the identity component of the norm-one group.

`exponentWeights_eq` gives the coefficient at $a$ of the weighted character numerator as $f(C_a)s(a)$ for the unique class $C_a$ containing its lifted character. `classSum_eq_signed` specializes to unit weights. On the regular rho cover the Weyl denominator times the sum of one character per oriented representation class equals
$$
\sum_a s(a)\,F.\mathrm{weightLift}(a)(y).
$$
The classes here are those defined by discrete occurrence in `ProductRealOrientedFamily`. The formula does not assert a packet identification or stability under stable conjugacy.

## Proof

Expand the full alternant of `ProductRealSignedTrace` as a finite sum of single coefficients, as in `ProductRealCoefficients`. The real Weyl orbit of a genuine character with regular differential is free by `translate_injective`. Hence the coefficient at the seed comes only from the identity. Multiplicativity and the square of the signature show that the signature at the identity is one.

Given an occurrence, realize the same seed with this absolute coefficient by `exists_signedNumerator`. Regularity excludes a negative stabilizer. The compact Cartan implies a full norm-one group, so the split action is trivial. The computed coefficient is nonzero, giving a common occurrence. The equivalence criterion of `ProductRealClassPartition` and transport of regular characters prove `DiscreteOccurrence.signed` for the original representation.

Finally each oriented weight lift has regular differential by the frame and discreteness hypotheses. `classNumerator_eq` identifies the numerator on any class supporting that lift with the computed orbit coefficients. Apply `exponentWeights_apply` to the class selected by the partition, then use `exponentWeights_spec` with constant weight one.
