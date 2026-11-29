# Proportional characters of irreducible admissible representations

Module `Langlands.Representation.Character.ProportionalSeparation`, namespace
`Langlands.CharacterSeparation`. It proves three results, the last two for a totally
disconnected, locally compact Hausdorff topological group `G : Type uG` with a Borel σ-algebra
and a Haar measure `μ`, and for representations on complex vector spaces `V : Type uV` and
`W : Type uW` in possibly different universes.

- `nonempty_linearEquiv_of_trace_proportional`: two simple modules `M`, `N` over a `ℂ`-algebra
  `A`, finite-dimensional over `ℂ`, whose traces satisfy `b · tr_M(r) = a · tr_N(r)` for every
  `r : A`, with `a ≠ 0`, are isomorphic as `A`-modules.
- `exists_distribution_ne_zero`: an irreducible admissible representation `ρ` of `G` has a
  nonzero distribution character: some Schwartz–Bruhat `f` has
  `Character.distribution μ ρ hρ f ≠ 0`.
- `nonempty_equiv_of_distribution_proportional`: if `ρ` and `σ` are irreducible admissible and
  `b · Character.distribution μ ρ hρ f = a · Character.distribution μ σ hσ f` for every `f`, with
  `a ≠ 0`, then `Nonempty (ρ.Equiv σ)`.

The last result with `a = b = 1` is the Library's
`CharacterSeparation.nonempty_equiv_of_distribution_eq` (module
`Langlands.Representation.Character.SeparationProof`), Bernstein–Zelevinsky 1976,
Corollary 2.20. The proofs follow that module and use its Hecke corner machinery.

## The proofs

**Simple modules with proportional traces.** `M` and `N` are nontrivial. At `r = 1` the identity
reads `b · dim M = a · dim N`, and `dim N > 0`, `a ≠ 0` give `b ≠ 0`. Suppose `M` and `N` are not
isomorphic. Then every `A`-linear map `M → N` or `N → M` is zero (Schur: a nonzero one is
bijective). The product `M × N` is semisimple, as the sum of the ranges of the two inclusions.
The projection `(x, y) ↦ (x, 0)` commutes with every `A`-endomorphism of `M × N`, because the
off-diagonal components of such an endomorphism vanish. The Jacobson density theorem
(`jacobson_density`), applied to this projection and to the finite set of the vectors `(m_i, 0)`
and `(0, n_j)` for bases `(m_i)` of `M` and `(n_j)` of `N`, gives `r : A` that acts on these
vectors as the projection: as the identity on `M` and as zero on `N`. The identity at `r` reads
`b · dim M = a · 0 = 0`, contradicting `b ≠ 0` and `dim M > 0`.

**A nonzero character.** Choose `v ≠ 0` in the space of `ρ` and a compact open subgroup `J`
fixing `v` (`exists_compactOpen_fixed`). On the test function of the unit of the Hecke corner of
`J` (`Hecke.HeckeAlgebra.toTestFunction` of `Hecke.HeckeAlgebra.Corner.toHeckeAlgebra μ J hJ 1`),
the distribution character is the trace of the corner action of `1` on the `J`-fixed vectors
(`distribution_corner`), which is the identity; so the value is `dim V^J`, which is positive
because `v ∈ V^J` and `V^J` is finite-dimensional by admissibility.

**Proportional characters.** Choose nonzero vectors `v` of `ρ` and `w` of `σ` and a compact
open subgroup `J` fixing both (`exists_compactOpen_fixed`). The `J`-fixed spaces are nonzero,
finite-dimensional by admissibility, and simple modules over the Hecke corner algebra of `J`
(`CompactCoefficientClass.isSimpleModule_fixedVectors`). For an element `r` of the corner, the
distribution characters of `ρ` and `σ` at the test function of `r` are the traces of `r` on the
fixed spaces (`distribution_corner`), so the hypothesis gives proportional traces with `a ≠ 0`,
and the first result gives a corner-module isomorphism `φ : V^J ≃ W^J`. For every corner
element `e`, `e · v = 0` if and only if `e · φ(v) = 0`, as `φ` is an injective corner-linear
map, and `φ(v) ≠ 0`. The Library's `Hecke.nonempty_equiv_of_cornerAction_eq_zero_iff` (module
`Langlands.Representation.Hecke.CornerDetermination`) turns this into `Nonempty (ρ.Equiv σ)`.
The lemmas `exists_compactOpen_fixed` and `distribution_corner` are those of
`Langlands.Representation.Character.SeparationProof`, and
`CompactCoefficientClass.isSimpleModule_fixedVectors` is in
`Langlands.Representation.CompactCoefficient.FixedLevelFiniteness`.

## Sources

I. N. Bernstein and A. V. Zelevinsky, *Representations of the group GL(n,F) where F is a
non-archimedean local field*, Russian Math. Surveys 31:3 (1976) (Library source
`bernstein-zelevinsky-1976-representations-gln`): Proposition 2.19 and Corollary 2.20 (printed
p. 21), linear independence of the characters of irreducible admissible representations. The
proportional form proved here is the case of two representations, with the Jacobson density
argument of the Library's proof of the equal-character case.
