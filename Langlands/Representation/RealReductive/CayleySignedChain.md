# Iterated signed Cayley induction

`ParabolicPair.HasSignedCayleyChain` records successive rank-one steps
through connected zero Levi subgroups. It is indexed by the inducing data,
a compact Cartan, a parameter on it, and the length. Each ambient group
is connected and satisfies `IsConnectedRealPoints`. The parameter at each
wall is dominant in the indicated chamber and regular on compact roots.

* At length one the exponent is zero and the coefficient is a signed
  finite-index induction of a connected limit (`IsWallLeviLimit`).
* Each further step requires nested split parts, the closed chamber
  condition, a unitary coefficient, and an imaginary exponent vanishing
  on the outer split part. The transported coefficient comes by
  `IsComponentExtensionInduction` from the next coefficient with the
  residual wall sign. The inner chain uses the induced inner exponent
  and the restriction of the compact parameter to the connected Levi.

This is a sufficient condition derived from the two induction identities
in `CayleyCommonParameter`. Induction on the chain proves `hasLimitSumAt`.
The terminal identity gives two limits. At each outer step
`hasLimitSumAt_of_innerInduction` doubles the inner sum, giving an
orthogonal Hilbert sum of $2^n$ unitary irreducible limits at the given
parameter. The count includes multiplicity. Their Hilbert universe can
be chosen independently of the coefficient universe.

`connected` extracts the ambient hypotheses from the two constructors.
`hasFineInductionSum` takes the limits in the coefficient universe and
uses the full Levi realization. The equivalence with existence of a fine
induction sum gives `hasCayleyDecomposition`. The results assume the
chain and do not assert its existence for arbitrary inducing data.
