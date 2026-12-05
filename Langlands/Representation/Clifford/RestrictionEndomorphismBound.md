# Decomposing intertwiners of restrictions, and endomorphisms of powers

This module holds three tools of Clifford theory for counting intertwiners of complex
representations of a group \(G\). None of them assumes finite dimension or admissibility.

1. For a normal subgroup \(N\) with abelian quotient, the intertwiners between restrictions to
   \(N\) decompose along the characters of \(G/ZN\).
2. Intertwiners between finite products of representations are matrices of intertwiners.
3. Intertwiners are unchanged by pulling back along a surjective homomorphism.

The twist \(\sigma\otimes\chi\) is `Langlands.twist χ σ` (module
`Langlands.Representation.Twist.Definitions`). The product of a family of representations
\(\rho_i\) is `piRepresentation ρ` (module `Langlands.Representation.Clifford.CoinductionIsotypic`).

## Decomposition along characters of \(G/ZN\)

Let \(N\) be a normal subgroup of \(G\) that contains every commutator. Let \(Z\) be a subgroup such
that \(ZN\) (`Z ⊔ N`) is normal of finite index. Let \(\rho\) on \(V\) and \(\sigma\) on \(W\) be
representations on which \(Z\) acts by the same character \(\omega\).

- `supQuotientLift N Z χ` is a character \(\chi\) of \(G/ZN\) composed with the quotient map.
  `le_ker_supQuotientLift` and `le_ker_supQuotientLift_inv` say that it and its inverse are
  trivial on \(ZN\).
- `restrictionIntertwiningMapEquivPi N ρ σ Z hcomm ω hω hω'` is the linear equivalence
  \[
  \mathrm{Hom}_N(\rho|_N,\sigma|_N)\;\cong\;\prod_{\chi\in(G/ZN)^\wedge}
  \mathrm{Hom}_G(\rho,\sigma\otimes\chi^{-1}).
  \]
  It is assembled from the module `Langlands.Representation.Clifford.RestrictionHomCount`:
  - The conjugation action `restrictedConjugation` of \(G\) on \(N\)-intertwiners is trivial on
    \(ZN\) (`isTrivial_restrictedConjugation`), so it descends to the finite abelian group \(G/ZN\).
  - `characterDecomposition` splits the space into eigenspaces of the characters of \(G/ZN\).
  - `eigenIntertwiningEquiv` identifies the eigenspace of \(\chi\) with
    \(\mathrm{Hom}_G(\rho,\sigma\otimes\chi^{-1})\).

  `nonempty_restriction_intertwiningMap_equiv` in that module is the special case where
  \(\sigma\cong\sigma\otimes\chi\) for every \(\chi\). The decomposition here needs no twist
  invariance.
- `finiteDimensional_finrank_restriction_le`: suppose that for every character \(\chi\) of \(G\)
  trivial on \(ZN\), \(\mathrm{Hom}_G(\rho,\sigma\otimes\chi)\) is finite-dimensional of dimension at
  most one. Then \(\mathrm{Hom}_N(\rho|_N,\sigma|_N)\) is finite-dimensional of dimension at most
  \([G:ZN]\), because \(G/ZN\) has \([G:ZN]\) characters (`card_characters_eq`).

## Schur bounds

- `finiteDimensional_finrank_intertwiningMap_le_one`: let \(\rho\) and \(\rho'\) be irreducible and
  let \(\mathrm{End}_G(\rho)\) be finite-dimensional of dimension at most one. Then
  \(\mathrm{Hom}_G(\rho,\rho')\) is finite-dimensional of dimension at most one. A nonzero
  intertwiner between irreducibles is bijective, and composing with its inverse
  (`intertwiningMapCongrRight`) identifies \(\mathrm{Hom}_G(\rho,\rho')\) with
  \(\mathrm{End}_G(\rho)\).
- `finiteDimensional_finrank_restriction_end_le`: in the setting of the decomposition, take
  \(\rho\) irreducible with \(\dim\mathrm{End}_G(\rho)\le1\) and \(Z\) acting on \(\rho\) by
  scalars. Then \(\mathrm{End}_N(\rho|_N)\) is finite-dimensional of dimension at most \([G:ZN]\).
  Every twist \(\rho\otimes\chi\) is irreducible (`Langlands.isIrreducible_twist_iff`), so the
  Schur bound applies to each factor of the decomposition. Unlike
  `finrank_restriction_intertwiningMap`, this bound does not need \(\rho\cong\rho\otimes\chi\).

## Restriction and pullback

- `restrictIntertwiningMap N ρ σ` restricts a \(G\)-intertwiner to a subgroup \(N\), keeping the
  same linear map. It is injective (`restrictIntertwiningMap_injective`). Hence
  `finiteDimensional_intertwiningMap_of_restriction`: if \(\mathrm{Hom}_N(\rho|_N,\sigma|_N)\) is
  finite-dimensional, so is \(\mathrm{Hom}_G(\rho,\sigma)\).
- `compIntertwiningMapEquivOfSurjective φ hφ ρ σ`: for a surjective homomorphism
  \(\varphi\colon H\to G\), the intertwiners between \(\rho\circ\varphi\) and \(\sigma\circ\varphi\)
  are exactly those between \(\rho\) and \(\sigma\), with the same underlying linear maps.

## Matrices of intertwiners

- `piSingle ρ i` is the inclusion of the factor \(\rho_i\) into the product of the \(\rho_i\).
  `piProj` (module `CoinductionIsotypic`) is the projection.
- `piIntertwiningMapEquiv ρ σ`: for a finite family \((\rho_i)\) and any family \((\sigma_j)\),
  \[
  \mathrm{Hom}_G\Big(\prod_i\rho_i,\prod_j\sigma_j\Big)\;\cong\;\prod_{j,i}\mathrm{Hom}_G(\rho_i,\sigma_j),
  \]
  sending \(T\) to the entries \(\mathrm{pr}_j\circ T\circ\mathrm{in}_i\). The inverse sends a
  matrix \((S_{ji})\) to \(v\mapsto\big(\sum_i S_{ji}(v_i)\big)_j\).
- `endEquivOfEquiv e`: an equivalence \(e\colon\rho\cong\sigma\) identifies \(\mathrm{End}_G(\rho)\)
  with \(\mathrm{End}_G(\sigma)\) by \(f\mapsto e\circ f\circ e^{-1}\).
- `endPiEquiv ρ k`: \(\mathrm{End}_G(\rho^k)\) is the space of \(k\times k\) matrices over
  \(\mathrm{End}_G(\rho)\).
- `finiteDimensional_finrank_end_of_piEquiv`: suppose \(\rho^k\cong\sigma^c\) with \(k>0\), and
  \(\mathrm{End}_G(\sigma)\) is finite-dimensional. Then \(\mathrm{End}_G(\rho)\) is
  finite-dimensional and
  \[
  k^2\dim\mathrm{End}_G(\rho)=c^2\dim\mathrm{End}_G(\sigma).
  \]
  Both sides are dimensions of the same space of endomorphisms, read through `endPiEquiv` and
  `endEquivOfEquiv`.

These are the standard counting steps of Clifford theory for a normal subgroup of finite index
with abelian quotient: multiplicities in a restriction are compared through dimensions of
intertwiner spaces. The proofs here are direct and do not follow a particular source.
