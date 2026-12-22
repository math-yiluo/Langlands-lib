# A rational cocharacter of the connected fixed group with no negative centralizer

The module `Langlands.Endoscopy.Weighted.FixedNegativeCentralizerCocharacter` states one
proposition, `FixedNegativeCentralizerCocharacterStatement`, and proves nothing. Its setting and
notation are those of `GradedAssociatedCocharacterStatement` in the module
`Langlands.Endoscopy.Weighted.GradedAssociatedCocharacter`: `grade`, the action of `μ_m` given by
`FiniteOrderAction.rootsGroup k m`, the fixed subgroup `j : C ⟶ G`, its identity component
`G₀ = identityComponent C` and `ι = identityComponentι C ≫ j : G₀ ⟶ G`.

## Statement

Let `k` be a finite field, `G` a connected reductive group over `k` with
`WaldspurgerGood N (ringChar k)` and
`splitRank ((GroupScheme.baseChange (toAlgebraicClosure k)).obj G) ≤ N` (absolute rank at most
`N`), `a` an action of `μ_m` on `G` with `(m : k) ≠ 0`, and `j : C ⟶ G` a closed subgroup
representing the fixed points of `a`, with `[Smooth C.X.hom]` and `[IsAffineHom C.X.hom]`. Let
`X ∈ grade a r` be nilpotent in the sense that `X ∈ Geometry.Building.cocharacterPositiveLie ν`
for some cocharacter `ν : 𝔾_m ⟶ G` over `k`. Then there is a cocharacter `χ : 𝔾_m ⟶ G₀` over `k`
such that

1. `X ∈ weightSpace (χ ≫ ι) (Gm.powerHom _ 2)`: `Ad(χ(t)) X = t² X`;
2. for every integer `i < 0` and every `c ∈ Lie(G)(k)` in the weight space of `χ ≫ ι` of the
   character `t ↦ t ^ i`, `⁅c, X⁆ = 0` implies `c = 0`.

The hypotheses are exactly those of `GradedAssociatedCocharacterStatement`. The bracket is that of
the scoped instances of `Langlands.GroupScheme.Lie.FieldAlgebraLie`. For `X = 0` the trivial
cocharacter satisfies both conclusions, since then every nonzero weight space of `χ ≫ ι` is zero.

## Mathematical origin

Conclusion 2 says that the centralizer `𝔤_X` of `X` lies in `⨁_{i ≥ 0} 𝔤(i; χ)`. Over an
algebraically closed field of good characteristic this holds for every cocharacter associated to
`X` in the sense of Jantzen, *Nilpotent orbits in representation theory* (source
`jantzen-2004-nilpotent-orbits-lie-theory`), §5.3, by Jantzen, Proposition 5.8 (when the derived
group is simply connected), and by Premet, *Nilpotent orbits in good characteristic and the
Kempf–Rousseau theory* (source `premet-2003-nilpotent-orbits-good-characteristic`), Theorem A(i).
The statement asks for such a cocharacter defined over the finite field `k` and with values in the
connected fixed group `G₀`. The associated cocharacters of `X` over a separable closure `L` of `k`
are the input of the proposition `AssociatedCocharacterDataStatement` in the module
`Langlands.Endoscopy.Weighted.AssociatedCocharacterData`. Passing from them to `χ` takes three
steps: choose one that commutes with `μ_m(L)`, then one defined over `k` (Galois descent), and
finally make `X` itself, and not only its weight-`2` component, of weight `2`.

If `Lie(G)` carries a nondegenerate `G`-invariant symmetric bilinear form, then conclusion 2 for
the weight `-(i + 2)` is equivalent to `⁅𝔤(i; χ), X⁆ = 𝔤(i + 2; χ)` (Jantzen, Lemma 5.7). For
`i ≥ 1` this surjectivity, restricted to the grades, is the second conclusion of
`GradedAssociatedCocharacterStatement`.
