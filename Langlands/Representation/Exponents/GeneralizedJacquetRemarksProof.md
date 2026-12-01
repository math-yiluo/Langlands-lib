# Renard VI.9.1: proof of the bound `b ≤ c(G, K)` and Remarks 1–2

Module `Langlands.Representation.Exponents.GeneralizedJacquetRemarksProof`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

The module contains one theorem,

`generalizedJacquetRemarks : GeneralizedJacquetRemarksStatement.{u, v}`,

for arbitrary independent universe levels `u` (field and group) and `v` (representation
carriers). Its type is exactly the Library proposition `GeneralizedJacquetRemarksStatement`
of module `Langlands.Representation.Exponents.GeneralizedJacquetRemarksStatements`. That
module and its Markdown give the statement and compare it with the source.

Source: David Renard, *Représentations des groupes réductifs p-adiques*, French edition
dated 9 July 2026, VI.9.1: the last sentence of the Proposition (`b ≤ c(G, K)`) and
Remarques 1 and 2 with their proof, printed pp.197–198 / PDF pp.203–204. Registered source
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

## What is proved

Let `k` be a nonarchimedean local field and `G` a connected reductive group over `k`, with
`G(k)` carrying its canonical topology and the stated locally compact and nonarchimedean
group instances. Let `χ` be a cocharacter. Write `N`, `M` and `N̄` for the rational points of
its dynamic radical, its centralizer and the dynamic radical of the inverse cocharacter. Let
`K` be a compact open subgroup and `g` an element commuting with every point of `M` and
satisfying `Jacquet.IsIwahoriContraction K N M N̄ g`. For a smooth complex representation
`ρ` on `V`, write `A` for the compressed action `v ↦ e_K(ρ(g) v)` on `V^K`, `V^K_0` for the
supremum of the kernels of its powers and `V^K_*` for the intersection of the ranges of its
powers. Then:

1. **Bound.** If `c` bounds `dim V^K` over all irreducible smooth representations of `G(k)`,
   then for every smooth representation and every `s ≥ c`, `V^K_* = Im A^s` and
   `V^K_0 = ker A^s`.
2. **Remark 1.** Every other `M`-central `g'` with the same Iwahori contraction property gives
   the same `V^K_0` and `V^K_*`, for every smooth representation.
3. **Remark 2.** There are compact open subgroups `C` of `N` and `C̄` of `N̄` such that, for
   every smooth representation, `V^K_0` is the kernel of the average `e_C` restricted to
   `V^K` and `V^K_*` is the image of `e_K ∘ e_{C̄}` on `V`.

No admissibility, finite length or finite generation is assumed of the representations. The
hypothesis on `c` concerns irreducible representations only; Renard's `c(G, K)` of the
uniform admissibility theorem VI.2.3 is such a bound.

## The implemented proof

The theorem is one application:

```lean
generalizedJacquetRemarks_of_uniformStabilization uniformCompressionStabilization.{u, v}
```

* `uniformCompressionStabilization : UniformCompressionStabilizationStatement.{u, v}`
  (module `Langlands.Representation.Exponents.UniformCompressionStabilization`) is the
  Proposition of VI.9.1 for the dynamic parabolic of a cocharacter. For the fixed data `k`,
  `G`, `χ`, `K` and an `M`-central Iwahori contraction `g`, it gives one exponent `b`, chosen
  before the representation. From `b` on, the power kernels and power ranges of `A` on `V^K`
  are `V^K_0` and `V^K_*`, and these two submodules are complementary.
* `generalizedJacquetRemarks_of_uniformStabilization` (module
  `Langlands.Representation.Exponents.GeneralizedJacquetRemarksReduction`) derives
  `GeneralizedJacquetRemarksStatement.{u, v}` from that Proposition, at the same universes.
  Its proof works in the given dynamic setting:
  - It shows that `N` and `N̄` are closed, that `M` normalizes both, and that `G(k)` is
    second countable. Hence the discrete quotient `G(k) ⧸ K` is countable.
  - **Bound.** The Proposition, applied to `g`, gives the complementary decomposition
    `V^K = V^K_0 ⊕ V^K_*` for every smooth representation. The theorem
    `Jacquet.stabilization_bound_of_separation` (module
    `Langlands.Representation.Jacquet.CompressionSeparationBound`) considers the
    endomorphism `A^c ∘ p` of `V^K`, where `p` is the projection onto `V^K_0` along `V^K_*`.
    This endomorphism is natural in the representation. It vanishes on every irreducible
    representation, whose `K`-fixed space has dimension at most `c`. The separation theorem
    `Jacquet.fixedVectorsSeparatedByIrreducibles` (module
    `Langlands.Representation.Jacquet.FixedVectorIrreducibleSeparation`), which uses the
    countability of `G(k) ⧸ K`, says that a natural family of endomorphisms of `K`-fixed
    vectors vanishing on all irreducible smooth representations vanishes on all smooth
    representations. Hence `A^c` kills `V^K_0` in general, and the stationary equalities
    hold from `c` on.
  - **Remarks 1 and 2.** `Jacquet.remarks_of_uniformStabilization` takes the closedness
    and normalization facts and, as its uniform hypothesis, the Proposition applied to every
    `M`-central Iwahori contraction `g'`. It gives the independence of the contracting
    element and the description of `V^K_0` and `V^K_*` by the averages `e_C` and `e_K e_{C̄}`.

  The Markdown of that module describes these steps in detail.

The dynamic setting gives the closedness of `N` and `N̄` and their normalization by `M`. The
reduction passes the `M`-centrality and Iwahori contraction hypotheses on `g` both to the
uniform stabilization Proposition and to `Jacquet.remarks_of_uniformStabilization`. There
they are used to compare the contracting elements and to establish the descriptions by the
averages. The route for the bound differs from Renard, who obtains `b ≤ c(G, K)` inside
the proof of the Proposition (VI.9.2–VI.9.3, printed pp.198–200 / PDF pp.204–206). The
Library proof derives the bound afterwards from the splitting and the separation by
irreducible representations.
