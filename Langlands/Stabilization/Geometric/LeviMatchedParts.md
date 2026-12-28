# Matching of stable semisimple parts under Levi induction

`LeviMatchedPartsStatement` is a derived criterion for constructing the
adjoint in Arthur, *A stable trace formula I. General expansions*, §1
(1.7)–(1.9), with the semisimple parts used for the induced terms of §2,
pp. 30–33. It uses `LeviInduction.MatchesParts` for a fixed Levi embedding
with identified central tori at the common set of places.

A stable semisimple part $p$ on the Levi side matches **at most one**
part $q$ of the ambient group. Matching means that there are representatives
of classes in the two parts for which the image of the Levi representative
is geometrically conjugate at every place to the ambient representative.
One may vary the central lifts and the components as allowed by those
classes. The two identity parts always match.

Let $C$ be any complex linear map from the ambient tests to the Levi tests.
Write $T_e$ for the pullback by $C$ of the ordinary basis distribution
indexed by $e$ on the Levi. The following are equivalent.

* For each $e$ with $T_e\ne 0$, there is a part $q$ matching the part of
  $e$ such that $T_e\in U_q$, the specified space of ambient distributions
  at $q$.
* There is a unique family $d_{e,q}\in U_q$ such that each row has finite
  support, $d_{e,q}$ vanishes unless the parts match and
  $\sum_q d_{e,q}(f)=T_e(f)$ for every ambient test $f$.

The first condition makes no demand on the part of a zero pullback.
The criterion concerns construction of an adjoint to $C$. It does not
assume agreement of $C$ with the constant term relation already carried by
the Levi induction, or assert membership in the spaces $U_q$ for arbitrary
maps $C$.
