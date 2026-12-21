# A graded associated cocharacter of a nilpotent element over a finite field

The module `Langlands.Endoscopy.Weighted.GradedAssociatedCocharacter` states one proposition,
`GradedAssociatedCocharacterStatement`, and proves nothing. It is the Lie-theoretic core of
Waldspurger, *Endoscopie et changement de caractéristique* (source
`waldspurger-endoscopie-changement-caracteristique-preprint`, SHA-256
`17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`), §2.9–2.10, pp. 26–28, in
the setting and with the notation of the module `Langlands.Endoscopy.Weighted.GradedNilpotentRaising`
(`grade`, the action of `μ_m` given by `FiniteOrderAction.rootsGroup k m`, the fixed subgroup
`j : C ⟶ G` and its identity component `G₀ = identityComponent C`).

## Statement

Let `k` be a finite field, `G` a connected reductive group over `k` with
`WaldspurgerGood N (ringChar k)` and
`splitRank ((GroupScheme.baseChange (toAlgebraicClosure k)).obj G) ≤ N` (absolute rank at most
`N`), `a` an action of `μ_m` on `G` with `(m : k) ≠ 0`, and `j : C ⟶ G` a closed subgroup
representing the fixed points of `a`, with `[Smooth C.X.hom]` and `[IsAffineHom C.X.hom]`. Write
`ι = identityComponentι C ≫ j : G₀ ⟶ G` and `dι = Lie.targetMapLinear ι k : Lie(G₀)(k) → Lie(G)(k)`.
Let `X ∈ grade a r` be nilpotent in the sense that `X ∈ Geometry.Building.cocharacterPositiveLie ν`
for some cocharacter `ν : 𝔾_m ⟶ G` over `k`. Then there is a cocharacter `χ : 𝔾_m ⟶ G₀` over `k`
such that

1. `X ∈ weightSpace (χ ≫ ι) (Gm.powerHom _ 2)`: `Ad(χ(t)) X = t² X`;
2. for every integer `i ≥ 1` and every `y ∈ grade a r` in the weight space of `χ ≫ ι` of the
   character `t ↦ t ^ (i + 2)`, there is `z` in the weight space of `χ` in `Lie(G₀)` of the
   character `t ↦ t ^ i` with `⁅dι z, X⁆ = y`. Since weight spaces are subspaces, this is the
   same as `y = ⁅X, dι z'⁆` for `z' = -z` in the same weight space, i.e. surjectivity of `ad X`.

The brackets are those of the scoped instances of `Langlands.GroupScheme.Lie.FieldAlgebraLie`.
The instance hypotheses on `C` are those needed to form `identityComponent C`; they follow from the
others (see the Markdown of `Langlands.Endoscopy.Weighted.GradedNilpotentRaising`).

## Relation to the source

Since `C` represents the fixed points of `μ_m`, its Lie algebra, which is that of `G₀`, is mapped by
`dι` onto the fixed vectors of `μ_m` in `Lie(G)`, i.e. onto the grade `0`. Conclusion 2 is
therefore the statement of the proof of E Lemme 2.9.2 that `ad(X)` maps `𝔤_{d,v,0}(i)` onto
`𝔤_{d,v,r}(i + 2)` for `i ≥ 1`, with the grading `𝔤_d(i)` given by the cocharacter `χ` instead of
the eigenvalues of `ad H`. In E the cocharacter arises as follows.

* E Lemme 2.9.1: a nilpotent `X ∈ 𝔤_{d,v,r}` lies in an `sl₂`-triple `(X, H, Y)` with
  `H ∈ 𝔤_{d,v,0}` and `Y ∈ 𝔤_{d,v,-r}`; its proof projects an ungraded triple to the grades and
  uses the argument of Carter, *Finite groups of Lie type*, p. 141, to restore `[H, Y] = -2Y`.
* Proof of E Lemme 2.10.2: the triple integrates to a homomorphism `SL₂ → G_d`, whose restriction
  to the diagonal torus is a cocharacter with differential `H`; since `H` lies in the grade `0`,
  this cocharacter lies in the grade-zero group `G_{d,v}`. For it `X` has weight `2`.
* Proof of E Lemme 2.9.2: by the representation theory of `sl₂`, `ad(X)` maps `𝔤_d(i)` onto
  `𝔤_d(i + 2)` for `i ≥ 1`; projecting to the grades gives conclusion 2.

E uses the hypothesis `(P_N)` (here `WaldspurgerGood N p` with absolute rank at most `N`) to apply
the usual theory of `sl₂`-triples and exponentials over `𝔽_q`. A route through cocharacters alone
is the theory of associated cocharacters in good characteristic (Premet, *Nilpotent orbits in good
characteristic and the Kempf–Rousseau theory*, J. Algebra 260 (2003); Jantzen, *Nilpotent orbits
in representation theory*, §5): under Jantzen's standard hypotheses an associated cocharacter `λ`
of `X` satisfies `X ∈ 𝔤(2; λ)` and `ad X : 𝔤(i; λ) → 𝔤(i + 2; λ)` is onto for `i ≥ -1`. The
statement records only what the conjugation argument of `GradedNilpotentRaisingStatement` uses.
