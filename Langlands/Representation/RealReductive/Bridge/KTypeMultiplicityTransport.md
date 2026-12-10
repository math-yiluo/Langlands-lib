# Multiplicities of compact types along equivalences and finite products

Module `Langlands.Representation.RealReductive.Bridge.KTypeMultiplicityTransport`.

The multiplicity of a finite-dimensional representation `τ` of `K` in a representation `ρ` of
`K` is the dimension of the space `gkIntertwiners ρ d τ` of `K`-intertwiners from the matrix
representation `τ`. `KTypeMultiplicityStatement` (module
`Langlands.Representation.RealReductive.KTypeMultiplicityStatement`, a hypothesis `hS` below)
says that these multiplicities are additive on the Grothendieck group of finite-length
Harish-Chandra modules, and that admissible modules with the same multiplicities of all
irreducible `K`-types are `K`-equivalent. This module applies the statement to finite families
and to Hilbert representations. The content is internal to the Library.

## Linear algebra

- `gkIntertwinersCongr`, `finrank_gkIntertwiners_congr`: a linear equivalence commuting with `K`
  identifies the spaces of intertwiners from `τ`, by composition, so it preserves
  multiplicities.
- `gkIntertwinersPiEquiv`, `finrank_gkIntertwiners_pi`: the intertwiners from `τ` into a finite
  product are the families of intertwiners into the factors, so the multiplicity in a finite
  product is the sum of the multiplicities (when these are finite).
- `isAdmissibleGKModule_pi`, `GKModule.pi`, `GKModule.isAdmissible_pi`: the product of a finite
  family of `(𝔤_ℂ, K)`-modules with the componentwise actions; it is admissible when the
  factors are.

## Consequences of the multiplicity statement

- `exists_compactEquiv_pi_of_finrank hS X Y hX hY h`: two finite families of admissible
  `(𝔤_ℂ, K)`-modules such that, for every irreducible continuous finite-dimensional `τ`, the sum
  of the multiplicities of `τ` in the `X i` equals that in the `Y j`, have `K`-equivalent
  products. Proof: apply the second clause of `KTypeMultiplicityStatement` to `GKModule.pi X`
  and `GKModule.pi Y`, whose multiplicities are those sums.
- `finrank_gkIntertwiners_eq_sum_of_grothendieck hS a X Y hXY d τ hτ hirr`: an identity
  `[X] = ∑ j, a j • [Y j]` in the Grothendieck group gives
  `m_τ(X) = ∑ j, a j * m_τ(Y j)` for every irreducible continuous `τ` (first clause of
  `KTypeMultiplicityStatement`: the multiplicity is a homomorphism on the Grothendieck group).

## Hilbert representations

- `finrank_gkIntertwiners_of_isOfHilbertRepresentation`: the multiplicities of a module realized
  on a Hilbert representation `π` are those of the action of `K` on the Harish-Chandra space of
  `π` (`harishChandraKAction`).
- `finrank_gkIntertwiners_eq_of_compact`: a linear equivalence of admissible Hilbert
  representations commuting with `K` preserves the multiplicities of their Harish-Chandra spaces
  (`harishChandraSpaceEquivOfCompact`).
- `finrank_gkIntertwiners_orthogonalSum`: for a finite orthogonal decomposition of `π` by
  intertwining isometric embeddings of admissible representations `τ' k`, the multiplicity of
  a continuous `τ` in the Harish-Chandra space of `π` is the sum of its multiplicities in the
  Harish-Chandra spaces of the `τ' k` (`orthogonalSumHarishChandraEquiv`, with finiteness of
  the multiplicities from `finiteDimensional_gkIntertwiners`).
