# Raising a graded nilpotent orbit over a finite field by an adapted cocharacter

The module `Langlands.Endoscopy.Weighted.GradedNilpotentRaising` states the finite-field Lie and
conjugacy input of Waldspurger, *Endoscopie et changement de caractéristique* (source
`waldspurger-endoscopie-changement-caracteristique-preprint`, SHA-256
`17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`), Lemmes 2.9.1 and 2.9.2
(pp. 26–27) together with the conjugation step at the start of the proof of Lemme 2.10.2 (p. 28).
It contains two definitions and one proposition; it proves nothing.

## Setting

* `k` is a finite field of characteristic `p` and `G : GroupScheme (Spec (CommRingCat.of k))` a
  connected reductive group (`IsConnectedReductive`).
* The tame grading is an action `a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G` of
  the diagonalizable group `μ_m = D(ℤ/m)` of `m`-th roots of unity over `k`, with `m` invertible
  in `k`. Over an algebraic closure `k̄` this is the automorphism `θ` of `G_{k̄}` given by a
  primitive `m`-th root of unity `ζ`, of order dividing `m`; since the Frobenius `σ` of `k̄/k` sends
  `ζ` to `ζ ^ q`, one has `σ θ σ⁻¹ = θ ^ q`. Conversely an automorphism of `G_{k̄}` of order dividing
  `m` with this compatibility descends to such an action over `k`. This is the situation of
  E §2.9, where the grading comes from the action of the tame inertia group through its characters
  `τ ↦ τ(ζ)` of order prime to `p`.
* The grades are the weight spaces of `μ_m`: for `r : ZMod m`, `grade a r` is the weight space
  `a.lieWeightSpace (𝟙 _) χ_r` in `Lie(G)(k)` of the character `χ_r : ζ ↦ ζ ^ r`, given by
  `DiagonalizableCharacter.evalCharacter` at `r`. Each grade is a `k`-subspace; this is E 2.9(1),
  where `𝔤_{d,v,r}` depends only on `r` modulo `ℤ`.
* The grade-zero group is the fixed subgroup of `a`, represented by a closed subgroup
  `j : C ⟶ G` (`a.fixedSubgroup.IsRepresentedBy j`, `IsClosedSubgroup j`), and its identity
  component `G₀ = identityComponent C`, which acts on `Lie(G)(k)` through
  `identityComponentι C ≫ j` and the adjoint action of rational points (the scoped instance
  `RationalLie.rationalAdjoint`). The instance hypotheses `[Smooth C.X.hom]` and
  `[IsAffineHom C.X.hom]` are needed to form `identityComponent C`. They follow from the other
  hypotheses: the Library theorem `Diagonalizable.FixedSmooth.fixedSubgroupSmooth` proves that a
  closed representative of the fixed subgroup of a diagonalizable action on a smooth affine group
  is smooth, and `C` is affine over `k` as a closed subscheme of the affine `G`.
* `s : S ⟶ G₀` is a maximal split torus of `G₀` over `k` (`IsMaximalSplitTorus`), playing the
  role of the torus `T_{d,v}` of E Lemme 2.7.2.

## Definitions

* `grade a r` — the grade `r` of the tame grading, as above.
* `weightAtLeast ν n` — for a cocharacter `ν : 𝔾_m ⟶ G`, the subspace `𝔤(≥ n; ν)` spanned by
  the weight spaces `weightSpace ν (Gm.powerHom _ i)` with `i ≥ n`, i.e. the vectors on which
  `Ad(ν(t))` acts through the characters `t ↦ t ^ i`, `i ≥ n`. E §2.9 describes the grading
  using `ad H` for the neutral element `H` of an `sl₂`-triple. If `H = dν(1)`, differentiating
  `t ↦ t ^ i` shows that `ad H` acts on the weight `i` space by the image of `i` in `k`.
  Hence each eigenspace is the sum of the weight spaces with that residue modulo `p`.
  Distinct weights can have the same residue even when each has absolute value less than `p`.
  The filtration here uses the integer weights of the cocharacter directly.

## The statement

`GradedNilpotentRaisingStatement`: let `k` be finite, `G` connected reductive over `k`, `N` a
natural number with `WaldspurgerGood N (ringChar k)` (the hypothesis `(P_N)` of E §1.1) and the
absolute rank of `G` at most `N`, expressed as the split rank of the base change of `G` to
`AlgebraicClosure k`:
`splitRank ((GroupScheme.baseChange (toAlgebraicClosure k)).obj G) ≤ N`. Let `a`, `C`, `j`, `G₀`,
`s` be as above, `r : ZMod m`, and `X ∈ grade a r` nilpotent. Then there are `g ∈ G₀(k)` and a
cocharacter `μ : 𝔾_m ⟶ S` such that, writing `ν = μ ≫ s ≫ identityComponentι C ≫ j` and
`Y = Ad(g) X`,

1. `Y` lies in the weight space of `ν` of the character `t ↦ t ^ 2`, and
2. for every `Z ∈ grade a r ⊓ weightAtLeast ν 3` there is `h ∈ G₀(k)` with `Ad(h) Y = Y + Z`.

Nilpotence is the rational notion of Kempf–Rousseau theory used in the Library's
`Geometry.Building.cocharacterPositiveLie` (Kaletha–Prasad, Definition 13.6.5): some cocharacter
`ν' : 𝔾_m ⟶ G` over `k` has `X ∈ 𝔤_{>0}(ν')`. It excludes the nonzero central toral elements,
which have weight `0` for every cocharacter. The element `X = 0` is included: it is nilpotent, and
the trivial cocharacter of `S` with `g = h = 1` satisfies the conclusion, since then
`weightAtLeast ν 3 = 0`.

## Relation to the source

* E Lemme 2.9.1 completes a nilpotent `X ∈ 𝔤_{d,v,r}` to an `sl₂`-triple `(X, H, Y)` with
  `H ∈ 𝔤_{d,v,0}` and `Y ∈ 𝔤_{d,v,-r}`, by projecting an ungraded triple to the grades and the
  argument of Carter, *Finite groups of Lie type*, p. 141.
* In the proof of E Lemme 2.10.2 the triple integrates to a homomorphism `SL₂ → G_d`.
  Restriction to `t ↦ diag(t,t⁻¹)` gives a cocharacter with differential `H` at `1` for which
  `X` has weight `2`. Its image is a split torus in `G_{d,v}`. A rational point `g` of
  `G_{d,v}` conjugates this torus into the maximal split torus `T_{d,v}`. This gives the
  cocharacter `μ` and the weight of the conjugated element in conclusion 1.
* E Lemme 2.9.2 says that `Ad(x)(X) = X + Z` has a solution `x ∈ G_{d,v}` for every
  `Z ∈ 𝔤_{d,v,r}(≥ 3)`; its proof shows that `ad X` maps `𝔤_{d,v,0}(i)` onto `𝔤_{d,v,r}(i + 2)`
  for `i ≥ 1` and solves the equation by successive approximation with exponentials of nilpotent
  elements. This is conclusion 2, for the conjugated element `Y`.

The statement uses the identity component of the fixed subgroup as the grade-zero group and its
rational points for both conjugations; this is at least as strong as conjugation by the full fixed
subgroup.
