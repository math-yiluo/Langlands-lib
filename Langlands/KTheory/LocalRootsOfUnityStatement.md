# The roots of unity of a nonarchimedean local field

`Langlands.KTheory.LocalRootsOfUnityStatement` is a universe-polymorphic
proposition. For every type `F : Type u` with `[Field F]`, `[ValuativeRel F]`,
`[TopologicalSpace F]` and Mathlib's `[IsNonarchimedeanLocalField F]`, put
`n := Nat.card (CommGroup.torsion Fˣ)`. The statement asserts the conjunction of

1. `0 < n`;
2. `(primitiveRoots n F).Nonempty`;
3. `rootsOfUnity n F = CommGroup.torsion Fˣ`, an equality of subgroups of `Fˣ`.

`CommGroup.torsion Fˣ` is the subgroup of units of finite order, that is, the
group of all roots of unity in `F`. Since `Nat.card` is zero on infinite
types, the first conjunct says that this group is finite, of order `n`. The
second gives an element `ζ` of `F` that is a primitive `n`-th root of unity.
Then `ζ` is a unit of order `n`, so it generates the whole torsion subgroup,
which is therefore cyclic of order `n`. The third conjunct says that the roots
of unity in `F` are exactly the `n`-th roots of unity.

`IsNonarchimedeanLocalField` places no condition on the characteristic, so
the statement applies to local fields of characteristic zero, the finite
extensions of the `p`-adic numbers, and of positive characteristic, the fields
of formal Laurent series over finite fields, alike.

This file states the result and does not prove it.

## Source

C. C. Moore, *Group extensions of p-adic and adelic linear groups*,
Publications Mathématiques de l'IHÉS 35 (1968), Chapter II, §3, printed
p. 169 (PDF p. 13), in the paragraph before Definition (3.1). Literature ID
`moore-1968-group-extensions`, SHA-256
`dfd467339cc20e6eb9bd5d3fbdb06ea2fea8efebdeb479ccaaa4a12529a740d4`.

Moore takes `k` to be a locally compact non-discrete field and writes: "Let
`E_k` be the group of roots of unity in `k`; then if `k ≠ ℂ`, `E_k` is a
finite group and hence cyclic of some order `n_k`." The norm residue symbol
of local class field theory is then a map `k* × k* → E_k`.

The statement keeps the nonarchimedean case of this assertion. Moore's `E_k`
is `CommGroup.torsion Fˣ` and his `n_k` is `n`. "Finite" is the first
conjunct. "Cyclic of order `n_k`" is the second, as explained above. The third
conjunct, `E_k = μ_{n_k}`, follows from the first by Lagrange's theorem and
is recorded so that `rootsOfUnity n F` can be used in place of `E_k`; it is
the group in which `Langlands.KTheory.hilbertNormResidue` takes its values.
The archimedean field `ℝ`, where `E_k = {±1}`, and the excluded field `ℂ`
are outside the statement.
