# Independence of scalar central-character spaces

Let `ρ` be a representation of a group `G` on a vector space `V` over a field
`k`, and let `centralCharacterSpace ρ χ 1` be the subrepresentation of vectors on
which every central element `z` acts by the scalar `χ(z)` (the exponent-one space
of `Langlands.Representation.Exponents.Central`).

## Contents

- `Subrepresentation.mapIntertwining f S` is the image of a subrepresentation
  `S` of `ρ` under an intertwiner `f : ρ → π`, as a subrepresentation of `π`;
  `Subrepresentation.mem_mapIntertwining` is its membership criterion
  (`w = f v` for some `v ∈ S`).
- `iSupIndep_centralCharacterSpace_one`: for an injective family of characters
  `χ i` of the centre, the spaces `centralCharacterSpace ρ (χ i) 1` are
  independent (`iSupIndep`): each meets the sum of the others in zero.
- `exists_mem_inf_centralCharacterSpace_of_map`: suppose a subrepresentation `S`
  equals the supremum of its intersections with these spaces, `f` is an
  intertwiner, `v ∈ S`, and `f v` lies in the space of `χ i₀` for the target
  representation. Then `f v = f a` for some `a` in `S` and in the space of
  `χ i₀` for the source.
- `eq_bot_or_eq_of_le_of_isIrreducible`: a subrepresentation contained in a
  subrepresentation `C` whose underlying representation is irreducible (in
  Mathlib's sense `Representation.IsIrreducible`) is `⊥` or `C`.
- `le_and_ker_inf_eq_bot_of_map`: with `S` split as above, suppose the space
  `C` of `χ i₀` is irreducible and some `v ∈ S` has a nonzero image `f v` of
  central character `χ i₀`. Then `C ≤ S` and `ker f ⊓ C = ⊥`.

## Proofs

Independence is the independence of joint generalized eigenspaces of a
commuting family of endomorphisms: the operators `ρ(z)`, `z` central, commute,
so Mathlib's `Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo`
makes the joint maximal generalized eigenspaces for distinct eigenvalue
functions `z ↦ χ i z` independent. Injectivity of `i ↦ χ i` gives injectivity of
these functions, and each scalar space lies in the corresponding joint
generalized eigenspace.

For the transfer, write `v` as a finite sum of components `a i` in
`S ⊓ centralCharacterSpace ρ (χ i) 1`. Intertwiners preserve the scalar
central-character spaces (`map_mem_centralCharacterSpace`), so
`f v - f (a i₀)` lies both in the target space of `χ i₀` and in the sum of the
target spaces of the other characters. Independence of the target spaces makes
it zero.

For the last statement, the component `a` of the transfer has `f a ≠ 0`, so
`S ⊓ C` and `ker f ⊓ C` are subrepresentations of the irreducible `C`; the first
is nonzero (it contains `a`), hence equals `C`, and the second does not contain
`a`, hence is zero.

## Mathematical use

These are the linear-algebra steps of the usual argument that compares
subrepresentations of a principal series through their Jacquet modules: when
the Jacquet module of the principal series is the direct sum of irreducible
spaces with pairwise distinct central characters, a subrepresentation's Jacquet
module is a sum of some of these spaces, and an intertwiner that is nonzero on a
vector of central character `χ` forces the space of `χ` into the
subrepresentation and out of the kernel. Compare Kazhdan and Patterson,
*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), proof of Theorem I.2.9, where
the same reasoning is used for the exceptional representations (pp. 72–73, PDF
pp. 39–40). Literature ID `kazhdan-patterson-1984-metaplectic-forms`. The
statements here are purely algebraic and hold for any group and field.
