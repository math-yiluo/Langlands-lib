# Reversing reciprocity in the torus correspondence

`Langlands.Endoscopy.TorusLLC.oppositeConvention` proves both equivalences of
`OppositeConventionStatement` from [the statement module](Statement.md).

## The finite Artin symbols

Fix a nonarchimedean local field $F$ of any characteristic. For each finite
subextension $E/F$, each finite abelian $K/E$ in the chosen algebraic closure
and each $w\in W_E$, both reciprocity conditions compare the same restriction
of $w$ to $K$ with an Artin symbol. Their right sides agree because

$$
\operatorname{Art}^{\mathrm{arith}}_{K/E}(r_E(w))
= \operatorname{Art}^{\mathrm{geom}}_{K/E}(r_E(w)^{-1})
= \operatorname{Art}^{\mathrm{geom}}_{K/E}((r.\mathrm{inv})_E(w)).
$$

Both equalities hold by definition, as recorded by
`Langlands.ClassFieldTheory.Local.Artin.arithmeticFiniteArtin_apply` and
`Reciprocity.inv_apply`. The universally quantified conditions are therefore
definitionally equal, so `Iff.rfl` proves their equivalence.

## Inverting the characters

For any field of characteristic zero with a topology and any projection $q$
as in the statement, the forward implication is `IsNormalizedTorusLLC.inv`
from [the family module](Family.md). Inversion is a bijection on characters,
so it preserves surjectivity and the fibres. It commutes with pullback and
preserves the norm-one condition, leaving the boundedness test on cocycles
unchanged. On an induced torus, identify its rational points with $E^\times$
by `inducedPointsEquiv`. For the character $\chi$ assigned to a cocycle,

$$
\chi^{-1}(r_E(w)^{-1}) = \bigl(\chi(r_E(w))^{-1}\bigr)^{-1} = \chi(r_E(w)),
$$

so the value at the identity cocharacter remains the same. Applying the same
lemma to the inverse data proves the reverse implication after rewriting by
`Reciprocity.inv_inv` and `Correspondence.inv_inv`. The proof compares the two
normalizations without requiring existence of reciprocity data or of a
normalized correspondence.
