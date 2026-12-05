# Finite determinant twists and the metaplectic tensor product

This module shows that twisting every block of a metaplectic tensor
product by the same finite character of the determinant does not change
the tensor of the restrictions to the determinant-power subgroups. Hence
it does not change the predicate `IsGenuineMetaplecticTensorProduct`.

## Setting

The inputs are those of the module `GenuineMetaplecticTensorProduct`. Here
\(F\) is a nonarchimedean local field, \(A\) a commutative group and
`B : BlockShape r` a block shape with block sizes \(r_i\). We have
`e : ℕ` with `he : (e : F) ≠ 0` and `hexp : ∀ a : A, a ^ e = 1`.
`σ` is a central two-cocycle on \(\mathrm{GL}_r(F)\) with values in \(A\),
and `D` is an open local splitting of its extension. `ε` is a faithful
character of \(A\). The block cocycles are `κ i`, with `H : Fˣ →* Fˣ →* A`
and `c : ℤ`, and `twistedBlockCocycle B κ H c i` is the \(i\)-th twisted
block cover. `m` compares the block cocycle with the pullback of `σ` to
the block diagonal subgroup. `Dᵢ i` are open local splittings of the
twisted block covers, and `hB : 0 < B.length`.

A finite character is a homomorphism `χ : Fˣ →* ℂˣ` with
`hχ : ∀ x, χ x ^ e = 1`, so \(\chi\) is trivial on \(F^{\times e}\).

## Results

- `kpDeterminantSmoothCharacter e σ he D χ hχ` is the Library character
  `kpDeterminantCharacter (projection σ) χ`, which sends \(g\) to
  \(\chi(\det p(g))\). It is packaged as a smooth character of the
  extension of `σ`; its kernel is open by
  `isOpen_ker_kpDeterminantCharacter`.
- `kpDeterminantSmoothCharacter_eq_one`: this character takes the value
  \(1\) on `determinantPowerPreimage σ e`, the preimage of the matrices
  whose determinant lies in \(F^{\times e}\).
- `kpBlockDeterminantTwist B e he ε κ H c Dᵢ π χ hχ` is the family whose
  \(i\)-th member is `π i` twisted by the Library functor
  `kpDeterminantTwist`, that is, multiplied by \(\chi\circ\det\circ p\) on
  the \(i\)-th twisted block cover.
- `coveredLeviBlockPowerTensorDeterminantTwistIso` gives an isomorphism
  from `coveredLeviBlockPowerTensor` of the twisted family to
  `coveredLeviBlockPowerTensor` of `π`, both genuine smooth representations
  of the power subgroup `coveredLeviPowerSubgroup B e σ` of the covered Levi.
  Its underlying linear map is the identity of the tensor product of the
  carriers.
- `IsGenuineMetaplecticTensorProduct.blockDeterminantTwist_iff`: for every
  character `ω` of the centre of the ambient cover and every genuine smooth
  representation `τ` of the covered Levi, `τ` satisfies the predicate for
  the twisted family and `ω` if and only if it satisfies it for `π` and `ω`.

## Proof

An element of `powerFactorPreimage B e κ H c i` projects to a matrix whose
determinant is an \(e\)-th power. The Library lemma
`comap_determinantPowerSubgroup_le_ker_kpDeterminantCharacter` then gives
\(\chi(\det p(x))=1\). So the restrictions `blockPowerRestriction … i` of
`π i` and of its twist have the same action, and the identity of the
carrier of `π i` is an equivalence of these representations.
`FiniteTensorFiltration.externalCongr` combines these identities into a
linear equivalence of the tensor products. That equivalence intertwines
the external tensor actions.

The power subgroup of the covered Levi acts on the tensor through the
surjective presentation `localAmbientPowerPresentation`, transported by
`coveredLeviPowerEquiv`. An element is the image of a tuple of block
elements \(y\), and `coveredLeviPowerTensor_projection` shows that it acts
on both tensors by the external tensor action of \(y\). Hence the
equivalence is an isomorphism of smooth representations.

For the equivalence of predicates, irreducibility of `τ` and the central
action are unchanged. A nonzero intertwiner \(f\) from one tensor to the
restriction of `τ` is composed with the isomorphism or its inverse. The
composite is nonzero at the image of the original vector, because the
isomorphism and its inverse compose to the identity.

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087,
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), registered as
`kaplan-lapid-zou-2023-classification` (SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`).
Before Definition 4.2, p. 1063 (PDF p. 23), they write \(\pi\chi\) for the
twist of \(\pi\) by the pullback of a character \(\chi\) of \(F^\times\)
along \(\det\circ p\). Definition 4.2 calls two irreducible genuine
representations weakly equivalent when they lie in one orbit of the
finite characters \(X_n(F^\times)\) under twisting. Remark 4.4, p. 1064
(PDF p. 24), says that for an irreducible genuine \(\pi\) of the Levi
cover \(G_\beta\) and a character \(\omega\) of \(G_\beta/H_\beta\), the
isomorphism class of \(\pi\cdot\omega\) depends only on the restriction of
\(\omega\) to \(Z(G_\beta)/Z_{H_\beta}(G_\beta)\simeq Z(G_r)/Z_{r,\mathrm{sml}}\).

Mezo, *Metaplectic tensor products for irreducible representations*,
Pacific J. Math. 215 (2004), 85–96,
[doi:10.2140/pjm.2004.215.85](https://doi.org/10.2140/pjm.2004.215.85),
Lemma 5.1, p. 94 (PDF p. 11). The implication (b) ⇒ (a) there says that
twisting each \(\rho_i\) by a character trivial on its power subgroup
leaves the metaplectic tensor product unchanged. The present module proves
the corresponding statement for the predicate
`IsGenuineMetaplecticTensorProduct` when every block is twisted by the same
character \(\chi\circ\det\circ p\).
