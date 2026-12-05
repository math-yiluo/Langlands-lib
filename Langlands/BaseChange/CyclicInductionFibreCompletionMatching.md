# Local matching with measures on the actual completions

`CyclicInductionFibreCompletionMatchingStatement` concerns a finite place `p`
of a number field `K` with a unique place `w` of `L` above it. Write `D` for
`Kₚ ⊗[K] L` with its module topology. The data include bicontinuous
isomorphisms `φ : Kₚ ≃ F` and `ψ : D ≃ E` with local fields that identify
the coefficient map and the given automorphisms of `L` and `E`. There are
bases of `D/Kₚ` and `E/F` indexed by `Fin d`.

The upper coordinate map `eH` from `GL(m, L_w)` to `GL(m, E)` applies
the inverse of `E → D → L_w` entrywise. Here the arrows are `ψ.symm`
and the tensor-to-completion identification. The lower
coordinate map `eG` from `GL(n + 1, Kₚ)` to `GL(md, F)` uses the rank
equality `n + 1 = md`, applies `φ` to the entries, and conjugates by an
element `x` supplied by the theorem. Let `q` be the lower rank relabelling
over `Kₚ` and let `eT` be the upper tensor-to-completion group map.

The maps `eG ∘ q.symm` and `eH ∘ eT` commute with the restriction embeddings
in the two bases. The lower map preserves regular semisimplicity in both
directions. If two functions match for the measures pushed forward from the
actual completions along `eG` and `eH`, their pullbacks match on the tensor
groups for the original lower measure pushed along `q` and the original upper
measure pushed along `eT.symm`. On the tensor side the character on `Kₚˣ`
is obtained by composing with `φ`, the automorphism is induced by `σK`,
and the transfer factor uses the element `ψ.symm e₀`.

This is the coordinate change for the finite-place matching used by Henniart
and Herb, *Automorphic Induction for GL(n) (over Local Non-Archimedean Fields)*,
§§7.5 and 8.9. The proof takes `x` from `cyclicInductionFibreTensorMatching`.
It factors the two maps by comparing matrix entries and rewrites the
pushforward measures and pullback functions by these factorizations.
