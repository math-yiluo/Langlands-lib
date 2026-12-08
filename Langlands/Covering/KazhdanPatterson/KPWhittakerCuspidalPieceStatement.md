# The cuspidal bottom piece of a generic genuine representation on the mirabolic cover

`KPWhittakerCuspidalPieceStatement` states, for covers of `GL_{r+1}(F)` over a nonarchimedean
local field `F`, the local fact about Whittaker functionals that Kazhdan and Patterson use in the
proof of Theorem II.2.5 (Metaplectic forms, Publ. Math. IHÉS 59, 1984, §II.2, p. 123). A genuine
smooth representation with a nonzero Whittaker functional contains a nonzero subspace that is
stable under the preimage of the mirabolic subgroup and whose coinvariants along the lifted
radicals of the maximal standard parabolics vanish. The module states this and does not prove it.

## The source

Kazhdan and Patterson write `G = GL_r(F)` (§0.2, p. 49). To keep the letter `r` free for the
Lean statement, this page writes `d` for their matrix size; the Lean statement is about
`GL_{r+1}(F)`, so `d = r + 1` there.

On p. 123, Kazhdan and Patterson take the mirabolic subgroup
`P = {g ∈ GL_d(F) : (0, …, 0, 1) g = (0, …, 0, 1)}`, its preimage `P̃` in the cover and the group
`Z̃⁰`, the inverse image of the scalar matrices. They regard an exceptional representation `V₀` as
a representation of `P̃` and assert, as the analogue of Bernstein and Zelevinsky, *Induced
representations of reductive p-adic groups I* (Ann. Sci. ÉNS 10, 1977), 3.5, a filtration
`V₀ ⊃ V₁ ⊃ … ⊃ V_{d-1} ⊃ 0` of `V₀` by `P̃`-submodules. They write it as a filtration over
`P̃ ×_{μ_n(F)} Z̃⁰` and say that `P̃` and `Z̃⁰` act on the last piece through the first and the
second factor. This page keeps that as the source's notation and does not read it as a
product of two commuting actions: by Kazhdan–Patterson, Proposition 0.1.1 and its proof (p. 42),
the commutator in the cover of a lifted scalar matrix and a lifted diagonal matrix is a Hilbert
symbol expression, which is nontrivial in general, so the lifts of scalar matrices need not
commute with `P̃`. Only the `P̃`-module structure is used below. The source gives

- `V_{d-1} = ind_{N*₊ × μ_n(F)}^{P̃}(e × ε) ⊗_{ℂ[μ_n(F)]} r(V₀)`, in the source's notation. Here
  `N*₊` is the upper unipotent group embedded in the cover by its canonical splitting, `e` is a
  nondegenerate character of `N*₊`, `ε` is the character of the coefficient group `μ_n(F)` by
  which it acts on `V₀`, and `r(V₀) = V₀ / ⟨π₀(n) v − e(n) v : v ∈ V₀, n ∈ N*₊⟩`, regarded as a
  `ℂ[μ_n(F)]`-module. As a `P̃`-module, `V_{d-1}` is the compact induction to `P̃` of the
  character `e × ε` of `N*₊ × μ_n(F)`, with the twisted coinvariants `r(V₀)` as multiplicity
  space;
- `r(V₀)` finite dimensional, and nonzero if `Wh(V₀) ≠ 0`;
- `V_{d-1}` cuspidal: if `N₁ ≠ 1` is a unipotent subgroup of `P` that is the unipotent radical of
  a parabolic subgroup of `G`, and `Ñ₁` is its lift to `P̃`, then the span of the vectors
  `v − π₀(n) v` with `v ∈ V_{d-1}` and `n ∈ Ñ₁` is all of `V_{d-1}`.

Inducing from `N*₊ × μ_n(F)` with the character `e × ε` and balancing over `ℂ[μ_n(F)]` makes the
coefficient group act on `V_{d-1}` by the scalar character `ε`, as it acts on `V₀`.

In Bernstein and Zelevinsky 3.5 the last piece of the filtration of a representation `τ` of the
mirabolic group is `(Φ⁺)^{k-1} Ψ⁺(τ^{(k)})` for the highest index `k`; for a representation of
`GL_d` restricted to the mirabolic group with `k = d` this is the compactly induced
representation from the nondegenerate character of the upper unipotent group, tensored with
the twisted coinvariants. Kazhdan and Patterson use the filtration only for `V₀`, but nothing in
the construction uses that `V₀` is exceptional.

## The statement

Throughout, `σ` is a central two-cocycle of `GL_{r+1}(F)` with values in `rootsOfUnity n F`,
`D : LocalSplitData (projection σ)` gives the cover its topology, and `(n : F) ≠ 0`.

- `kpMirabolicPreimage σ` is the preimage under the projection of
  `GeneralLinear.mirabolic r F`, the invertible matrices with last row `(0, …, 0, 1)`: this is
  `P̃`.
- `kpTwoBlockRadical σ D hn m hm hmr`, for `0 < m < r + 1`, is the lifted unipotent radical
  `ClosedSemidirect.Triple.U` of `kpParabolicTriple σ D hn` at the block shape
  `ProductLeviChamber.twoBlock (r + 1) m hm hmr`, the shape `(m, r + 1 − m)`. These are the
  radicals of the maximal standard parabolics; all of them lie in `P̃`.
- `KPWhittakerCuspidalPiece σ D hn ρ`, for a representation `ρ` of the cover on `V`, says that
  there is a submodule `W` of `V` with
  1. `W ≠ ⊥`;
  2. `ρ x w ∈ W` for every `x ∈ kpMirabolicPreimage σ` and `w ∈ W`;
  3. for every `0 < m < r + 1`, `W` is contained in the span of the vectors `ρ x w − w` with
     `x ∈ kpTwoBlockRadical σ D hn m hm hmr` and `w ∈ W`, that is, the coinvariants of `W`
     along that radical vanish.
- `KPWhittakerCuspidalPieceStatement` asserts `KPWhittakerCuspidalPiece σ D hn ρ.obj.representation`
  for every such cover, every faithful coefficient character `ε`, every nontrivial unitary
  additive character `ψ` of `F` and every genuine smooth representation
  `ρ : KPGenuineSmoothRep σ D.topology ε` whose space of Whittaker functionals
  `kpWhittakerFunctionals σ D hn ψ ρ.obj.representation` is not `⊥`.

## Relation to the source

The statement is derived from the assertions of p. 123 listed above; it is not displayed there
as a separate result. With `d = r + 1` it follows from them with `W = V_{d-1}`:

- `V_{d-1}` is a `P̃`-submodule of `V₀` (condition 2).
- If `Wh(V₀) ≠ 0` then `r(V₀) ≠ 0`, so `V_{d-1} ≠ 0` (condition 1). The Whittaker functionals of
  `kpWhittakerFunctionals` are the linear forms `ℓ` with `ℓ(ρ(x) v) = θ(x) ℓ(v)` on the lifted
  upper unipotent group for the standard character `θ` of `ψ`, so a nonzero one is a nonzero
  linear form on the quotient `r(V₀)` for the character `e = θ`.
- The radicals of the shapes `(m, d − m)` with `0 < m < d` are among the subgroups `N₁` of the
  cuspidality assertion (condition 3).

The statement differs from the source in two ways.

- **Generality.** It is asserted for every genuine smooth representation of every cover given by
  a central two-cocycle with values in the `n`-th roots of unity and a local splitting, not only
  for the exceptional representations `V₀` of the covers of Kazhdan and Patterson. The
  filtration of Bernstein and Zelevinsky is built from the action of the lifted unipotent
  subgroups and of the preimages of the smaller mirabolic subgroups, which exist for every such
  cover because `n` is invertible in `F`; the exceptional property of `V₀` plays no role in it.
- **Only maximal standard radicals, and an existential form.** The statement keeps of the
  filtration only the existence of its last piece, and of the cuspidality only the radicals of
  the maximal standard parabolics. The source's assertion also covers unipotent radicals inside
  `P` of parabolics that are not standard; the statement does not. The maximal standard radicals
  suffice for every proper standard parabolic `Q`: `Q` is contained in a maximal standard
  parabolic `M`, the unipotent radical of `M` lies in that of `Q`, and the lift of the radical of
  `M` lies in the lift of the radical of `Q`, because the canonical splitting of the radical of
  `Q` restricts to a splitting of the radical of `M` and such a splitting is unique. So the span
  of the vectors `ρ x w − w` with `x` in the lifted radical of `Q` contains the span for `M`, and
  condition 3 for `M` gives the vanishing of the coinvariants of `W` along the lifted radical of
  `Q`. This is what the proof of Theorem II.2.5 uses (p. 125): the cuspidality of the bottom
  pieces along standard radicals.
