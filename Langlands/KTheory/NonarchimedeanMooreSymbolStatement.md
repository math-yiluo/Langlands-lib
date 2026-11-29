# Moore's theorem for continuous Steinberg symbols on a nonarchimedean local field

The module `Langlands.KTheory.NonarchimedeanMooreSymbolStatement` defines the
proposition `Langlands.KTheory.NonarchimedeanMooreSymbolStatement.{u,v}`. It
states the nonarchimedean case of Moore's Theorem 3.1 for bimultiplicative
symbols, and its consequence for symbols with values in `μₙ(F)`. The file
states the theorem and does not prove it.

## The field and the order `n`

The proposition quantifies over every field `F : Type u` with Mathlib's
`ValuativeRel F`, `TopologicalSpace F` and `IsNonarchimedeanLocalField F`. That
class asks for the valuative topology, local compactness and a nontrivial
valuation. It covers finite extensions of `ℚ_p` and fields of Laurent series
over a finite field, and carries no characteristic hypothesis.

`CommGroup.torsion Fˣ` is the subgroup of units of finite order, that is, the
group of all roots of unity in `F`, written `E_k` by Moore. The order `n` is
`Nat.card (CommGroup.torsion Fˣ)`, bound by `let`. Since `Nat.card` is `0` on
infinite types, the first conclusion `0 < n` says that this group is finite. The
next two conclusions are `(primitiveRoots n F).Nonempty`, so `F` has a
primitive `n`-th root of unity, and the equality of subgroups of `Fˣ`
`rootsOfUnity n F = CommGroup.torsion Fˣ`. These are the facts that Moore
records before Definition 3.1: the group of roots of unity is finite and
cyclic of order `n`.

The remaining two clauses are stated for every instance `NeZero n` and every
witness `hζ : (primitiveRoots n F).Nonempty`. The first two conclusions supply
both, so the clauses are not vacuous. Both are proofs of propositions, so
`hilbertNormResidue hζ` is the same function for every choice. This is the
arithmetic Hilbert symbol of order `n` from `Langlands.KTheory.HilbertNormResidue`,
with values in `rootsOfUnity n F`.

## Symbols and coefficients

A symbol is a `SteinbergSymbol F A` from `Langlands.KTheory.MilnorK2`: a
function `Fˣ → Fˣ → A`, multiplicative in each argument, with value `1` on
every pair of units whose sum is `1`. Its continuity is joint continuity of
`fun p : Fˣ × Fˣ => s p.1 p.2` for the product of Mathlib's topology on `Fˣ`.
Because `F` is a topological division ring, Mathlib's `Units.isEmbedding_val₀`
identifies that topology with the subspace topology from `F`. This is Moore's
condition (5) on `k* × k*`.

The bimultiplicative symbols with the Steinberg relation are exactly the
bimultiplicative members of Moore's group `S_k(A)`, conditions (1)–(4) of
Definition 3.1. A bimultiplicative function satisfies the cocycle identity (1)
and has value `1` when one argument is `1`. Milnor (printed pp. 94–95) proves
that every Steinberg symbol is skew-symmetric and satisfies `c(x, -x) = 1`. These
give (2) `b(s, t) = b(t⁻¹, s)`, (3) `b(s, t) = b(s, -st)`, and with the Steinberg
relation (4) `b(s, t) = b(s, (1 - s)t)`. Conversely, (4) with `t = 1` is the
Steinberg relation. Moore also notes, printed p. 171, that for bilinear `b`
conditions (1)–(4) reduce to one identity. Steinberg cocycles that are not
bimultiplicative are outside the statement.

The coefficient group `A : Type v` lies in a universe independent of the
field's. It is a commutative group with a topology, with Mathlib's
`IsTopologicalGroup`, `LocallyCompactSpace`, `TopologicalSpace.SeparableSpace`
and `T2Space`. These are Moore's locally compact separable abelian groups, with
the Hausdorff condition made explicit; it is part of the usual meaning of a
locally compact group. `SeparableSpace`
asks for a countable dense subset. If Moore's "separable" is read as second
countable, the Lean hypothesis is weaker, because every second countable space
is separable, and the Lean statement contains that reading.

## The factorization

For every such `A` and every jointly continuous `s : SteinbergSymbol F A`, the
proposition asserts a unique `f : CommGroup.torsion Fˣ →* A` with

```text
s a b = f (hilbertNormResidue hζ a b)   for all a b : Fˣ.
```

Here the value of the Hilbert symbol, a unit with `n`-th power `1`, is viewed
in the torsion subgroup. Its membership proof is `isOfFinOrder_iff_pow_eq_one`
applied to `n`, `NeZero.pos n` and `mem_rootsOfUnity`. Existence is Moore's
equality `S_0(A) = S(A)` on bimultiplicative symbols, where for nonarchimedean
`k` the group `S_0(A)` consists of the functions `f((s, t))` with
`f ∈ Hom(E_k, A)`. Uniqueness is Moore's remark that the range of the norm
residue symbol generates `E_k`, so that `S_0(A) ≅ Hom(E_k, A)`. The
homomorphism `f` is an abstract homomorphism. The torsion subgroup is finite
and `Fˣ` is Hausdorff, so its subspace topology is discrete and every such `f`
is continuous.

## Coefficients in `μₙ(F)`

The last clause takes `A = rootsOfUnity n F` with the subspace topology from
`Fˣ`. Every jointly continuous `s : SteinbergSymbol F (rootsOfUnity n F)` is
asserted to satisfy `s a b = hilbertNormResidue hζ a b ^ k` for all `a, b`, for
exactly one natural number `k < n`. This is Moore's corollary, printed p. 169,
that the norm residue symbol and its powers are the only functions with his
properties (1)′–(5)′. It follows from the factorization: `μₙ(F)` is finite and
discrete, hence locally compact, separable and Hausdorff, and the
endomorphisms of a cyclic group of order `n` are the `k`-th power maps for
`0 ≤ k < n`, which are distinct. Two exponents for the same symbol would give
two homomorphisms through which it factors, so the exponent is unique by the
uniqueness of `f`. For `n = 1`, as for Laurent series over the field with two
elements, the torsion subgroup is trivial, and the factorization says that
every jointly continuous Steinberg symbol with such coefficients is trivial.

## Normalization

`hilbertNormResidue` uses the arithmetic Artin map, with Milnor's order of
arguments (Remarks 15.9–15.10). Moore takes the norm residue symbol from
Artin–Tate, *Class Field Theory*, and Serre, *Corps locaux*, his references [3]
and [33]. The opposite Artin convention replaces the symbol by its inverse. Inversion is an automorphism of the torsion subgroup. A symbol
`f ∘ h` therefore equals `(f ∘ inv) ∘ h⁻¹`, and `h ^ k = (h⁻¹) ^ k'` for the
residue `k'` of `-k` modulo `n`. Hence the proposition is equivalent to its
version for the inverse symbol. The archimedean cases of Theorem 3.1
(Theorem 3.2) are not part of this statement.

## Sources

C. C. Moore, *Group extensions of p-adic and adelic linear groups*,
Publications Mathématiques de l'IHÉS 35 (1968), §3, printed pp. 169–170
(PDF pp. 13–14): properties (1)′–(5)′ of the norm residue symbol and the
corollary on its powers, Definition 3.1, the group `S_0(A)` and Theorem 3.1.
The remark on bilinear `b` is on printed p. 171 (PDF p. 15). Literature ID
`moore-1968-group-extensions`, SHA-256
`dfd467339cc20e6eb9bd5d3fbdb06ea2fea8efebdeb479ccaaa4a12529a740d4`.

John Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics
Studies 72 (1971), §11, printed pp. 94–95, for the definition of Steinberg
symbols, their skew-symmetry and `c(x, -x) = 1`; §15, Remarks 15.9–15.10,
printed pp. 151–152, for the normalization of the Hilbert symbol. Literature
ID `milnor-1971-introduction-algebraic-k-theory`, SHA-256
`cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.
