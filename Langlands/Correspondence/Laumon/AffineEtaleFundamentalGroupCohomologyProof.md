# Proof of `AffineEtaleFundamentalGroupCohomologyStatement`

Module `Langlands.Correspondence.Laumon.AffineEtaleFundamentalGroupCohomologyProof`. The
theorem `Langlands.Henniart.Laumon.affineEtaleFundamentalGroupCohomology` proves
`Langlands.Henniart.Laumon.AffineEtaleFundamentalGroupCohomologyStatement` (module
`Langlands.Correspondence.Laumon.ProPCoverComparison`) at its universe parameter `u`.

The statement is Katz, *Local-to-global extensions of representations of fundamental groups*
(Ann. Inst. Fourier 36, 1986), Lemma (1.4.3), p. 79: for a connected affine scheme `Z` on which
the prime `p` vanishes and a geometric point `z : Spec Ω ⟶ Z` (`Ω` separably closed), the
étale cohomology `Hᵠ(Z_ét, ℤ/p)` is isomorphic to the continuous cohomology
`Hᵠ(π₁(Z, z), 𝔽_p)` with trivial coefficients, for every `q`, and the latter vanishes for
`q ≥ 2`. Here `π₁(Z, z)` is `Aut (Scheme.FiniteEtale.fiber z)`, the automorphism group of the
fibre functor on finite étale `Z`-schemes, and the continuous cohomology is Mathlib's
`continuousCohomology` of the trivial representation on `ULift (ZMod p)`.

## The vanishing in degrees `≥ 2`

This is `Langlands.FiniteEtaleGalois.subsingleton_continuousCohomology_fiber`
(`Langlands/AlgebraicGeometry/FiniteEtaleGaloisLevels.lean`). Katz, (1.4.6), pp. 80–81, deduces
the lemma by passing to the direct limit of the Hochschild–Serre spectral sequences of the finite
connected Galois covers of `Z`. The Library proof instead adapts Serre's argument for a field
(*Galois Cohomology*, II.2.2, Proposition 3, p. 75: the Artin–Schreier sequence and the additive
acyclicity of a separable closure) to explicit homogeneous cochains at the finite levels of
`π₁(Z, z)`, through these modules:

- `Langlands/Cohomology/HomogeneousCochainFunctions.lean`: homogeneous cochains as functions
  `(Fin (n + 1) → X) → M`, with the deletion differential and the cone operators whose
  contracting-homotopy identity makes positive-degree cocycles coboundaries.
- `Langlands/Cohomology/ArtinSchreierCochainDescent.lean`: the algebraic Artin–Schreier descent.
  The input is a family of surjections `q i : π →* G i` of a group `π` onto finite groups, with
  rings `B i` of characteristic `p` on which `G i` acts, such that each `B i` has an element of
  trace `1`, the Frobenius-fixed elements of each `B i` (the solutions of `b ^ p = b`) are
  precisely the image of the prime field `ZMod p`, and every element of a level `B i` becomes of
  the form `r ^ p - r` under an equivariant ring map to a level `B j` with `ker q j ≤ ker q i`.
  (They lie among the `G i`-invariant elements of `B i`, in general as a proper subset.) Then
  every diagonally `π`-invariant `ZMod p`-valued cocycle of degree `n + 2` that is right
  invariant under some `ker q i`, that is, factors through the finite quotient `G i`, is the
  differential of a diagonally `π`-invariant `ZMod p`-valued cochain that is right invariant
  under some `ker q j`, that is, factors through `G j`.
- `Langlands/Cohomology/ContinuousCohomologyFunctions.lean`: Mathlib's continuous cohomology of a
  topological group with values in a discrete representation, described by homogeneous cochain
  functions; in particular `Langlands.HomogeneousCochain.subsingleton_continuousCohomology_succ`
  (vanishing from a cochain criterion) and
  `Langlands.HomogeneousCochain.oneAddEquivOfTrivial` (first cohomology of a trivial
  representation as continuous characters).
- `Langlands/Cohomology/ArtinSchreierContinuousVanishing.lean`: for a compact, totally
  disconnected group `π` with such a family of quotients whose kernels `ker q i` are open and
  cofinal among the open normal subgroups (every open normal subgroup contains some `ker q i`),
  the continuous cohomology with trivial coefficients `𝔽_p` vanishes in degrees `≥ 2`
  (`Langlands.HomogeneousCochain.subsingleton_continuousCohomology_of_artinSchreier`).
- `Langlands/RingTheory/ConnectedGaloisTrace.lean`: for a formally unramified algebra of
  essentially finite type without nontrivial idempotents and a faithful action of a finite group,
  an element of trace one exists; in such a ring of characteristic `p`, the solutions of
  `b ^ p = b` are the elements of `𝔽_p`.
- `Langlands/AlgebraicGeometry/FiniteEtaleGaloisLevels.lean`: the pointed Galois objects of
  `Z.FiniteEtale` give such a system for `π₁(Z, z)`, with the rings of global functions, and
  Artin–Schreier equations are solved after a finite étale surjective cover.

## Each degree

The isomorphisms `Hᵠ(Z_ét, ℤ/p) ≃+ Hᵠ(π₁(Z, z), 𝔽_p)` are built separately for `q = 0`,
`q = 1` and `q = n + 2`.

- Degree `0`. `AlgebraicGeometry.Scheme.nonempty_addEquiv_sheafH_zero_constantZMod`
  (WeilConjectures, `AlgebraicGeometry/Sites/Kummer.lean`) identifies `H⁰(Z_ét, ℤ/p)` with
  `ZMod p` on a connected scheme. Mathlib's `ContinuousCohomology.zeroIso` identifies the
  continuous cohomology in degree `0` with the invariants of the representation, and
  `invariantsTrivialAddEquiv` (in this module) identifies the invariants of a trivial
  representation with the whole space `ULift (ZMod p)`.
- Degree `1`. `AlgebraicGeometry.Scheme.FiniteEtale.exists_isFundamentalGroup` (WeilConjectures,
  `AlgebraicGeometry/FundamentalGroup/Basic.lean`) gives a profinite group `G` that is a
  fundamental group of the fibre functor.
  `AlgebraicGeometry.Scheme.EtaleTorsor.sheafHEquivContinuousMonoidHom` together with its
  additivity `sheafHEquivContinuousMonoidHom_add` (WeilConjectures,
  `AlgebraicGeometry/FundamentalGroup/Torsor.lean` and `TorsorCoefficients.lean`) identifies
  `H¹(Z_ét, ℤ/p)` additively with the continuous characters `G → ℤ/p`. Mathlib's
  `PreGaloisCategory.toAutContinuousMulEquiv` is a topological group isomorphism from `G` to
  `Aut (fiber z)`; composition with it (`continuousMonoidHomCongrLeft`, in this module) moves the
  characters to `Aut (fiber z)`. Finally
  `Langlands.HomogeneousCochain.oneAddEquivOfTrivial` identifies these characters with the
  continuous cohomology in degree `1` of the trivial representation. For base change along a
  morphism `f : X ⟶ Y` of connected schemes and a geometric point `s` of `X`, the monodromy
  character at `s` of the pulled-back torsor is the monodromy character at `s ≫ f` of the
  original torsor, composed with the induced map `π₁(X, s) → π₁(Y, s ≫ f)`
  (`AlgebraicGeometry.Scheme.EtaleTorsor.monodromy_pullback`, WeilConjectures,
  `AlgebraicGeometry/FundamentalGroup/TorsorPullback.lean`). This is a statement about torsors;
  this module states no pullback compatibility of the cohomology groups themselves.
- Degrees `n + 2`. Both sides are subsingletons: the étale side by
  `AlgebraicGeometry.Scheme.subsingleton_sheafH_constantZMod_of_isAffine` (WeilConjectures,
  `AlgebraicGeometry/Sites/ArtinSchreier.lean`, from the Artin–Schreier sequence on an affine
  scheme), the group side by the vanishing above. `AddEquiv.ofUnique` gives the isomorphism.

## Auxiliary declarations

- `invariantsTrivialAddEquiv`: the invariants of `ContRepresentation.trivial k G V` are
  additively equivalent to `V`.
- `continuousMonoidHomCongrLeft e`: for a topological group isomorphism `e : G ≃ₜ* H`,
  composition with `e` is an additive equivalence `Additive (H →ₜ* M) ≃+ Additive (G →ₜ* M)`.

The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
