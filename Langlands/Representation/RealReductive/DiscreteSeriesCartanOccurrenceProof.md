# Occurrence of genuine characters on an elliptic Cartan

`discreteSeriesCartanOccurrence` proves part (b1) of the compact Cartan
character formula. Given the genuine character $\eta$ and the absence of a
negative Weyl stabilizer, `exists_isRhoCoverDifferential` supplies its
differential $\lambda$. By uniqueness of the differential,
`exists_cartanOccurrence_of_differential_cases` reduces the assertion,
including both implications about the type of the representation, to two
constructions. Both choose trivial split character.

## Regular differential

Work on the identity component $S$ of the norm-one group. The fundamental
series theorem and `blattnerCartanTrace` give regular parameter existence
on the full norm-one slice of $S$. The regular differential occurrence
lemma transfers the parameter to its compact Cartan, realizes the discrete
series there with the compact Cartan character formula, and identifies the
prescribed numerator. Induction across the finite component group yields a
discrete series modulo the split component with a regular character and a
nonzero coefficient at $\eta$.

## Singular differential

Use `exists_unitaryEllipticCartanLimit_of_singularDifferential` from
`CartanUnitaryEllipticOccurrence` with `nondegenerateLimitExistence` on $S$.
The stabilizer condition permits the choice of a positive system with
nondegenerate transferred parameter. The resulting limit has a regular
character by Harish-Chandra regularity, and the compact Cartan limit formula
gives the required numerator. The conjugate limits supply the summands in
the restriction of the induced constituent, so the resulting representation
is a nondegenerate limit modulo the split component even when the norm-one
group is disconnected. In both cases the nonzero coefficient comes from
the induced elliptic Cartan numerator argument with the same stabilizer
condition.

For the representation-theoretic background see Knapp, *Representation
Theory of Semisimple Groups* (1986), §X.5, printed pp. 355–356, on character
regularity, Theorem 12.26 and Corollary 12.27, printed pp. 460–461, on
limits, and §XII.8, printed pp. 470–471, on passage through components.
