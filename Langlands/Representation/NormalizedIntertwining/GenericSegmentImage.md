# Images of longest intertwining operators on segments of a generic unitary representation

## Statement

`GenericSegmentImageStatement` says the following. Let `π` be a representation of
`GL_{n+1}(F)` that is generic (the Library's `Whittaker.IsGeneric ψ n`, which includes
irreducibility and admissibility) and unitarizable. Suppose
`π ≅ F.canonicalTopologicalData.twistedProductInduced C δ v`, that is,
`π ≅ δ_1[v_1] × ⋯ × δ_q[v_q]`, with `δ_l` irreducible, unitarizable and square-integrable,
`v` antitone and `|v_l| < 1/2`. Let `a ∈ ℝ`, `k ∈ ℕ` and `b = a + k`. Consider the uniform
block shape `BlockShape.uniform (k + 1) (n + 1)`, the blocks `π, …, π` and the parameter
`(b, b - 1, …, a)` (coordinate `j` equal to `a + k - j`), and let `w = Fin.revPerm`. Then:

- `N(w, π ⊗ ⋯ ⊗ π, (b, …, a))` is holomorphic there. This is MW's
  `N(w, π[b] ⊗ ⋯ ⊗ π[a], 0)`, the twists being carried by the parameter.
- For every value `A`, the image of `A` is irreducible.
- The image of `A` is isomorphic to the normalized block induction, for the shape
  `scaledShape C (k + 1)` with blocks `(k+1) N_l`, of any representations `J_l` that are
  irreducible heads (`Classification.IsIrreducibleHead`) of
  `δ_l[v_l + b] × ⋯ × δ_l[v_l + a]`. These are MW's `J(δ_l, v_l + a, v_l + b)` (§I.5).

`scaledShape C r` is the shape `(r N_1, …, r N_q)` of `r n` for a shape `(N_1, …, N_q)`
of `n`.

`F : PadicField p` carries its canonical topological datum, `ψ` is a unitary additive
character of `F`, and `ν ∈ LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ`
is a Haar measure on `F` self-dual for `ψ`. The blocks are smooth representations in the
universe `max uF uV`, as the Library's Rankin–Selberg factors require. The operators
`N(σ, π, s)`, their presentations, holomorphy and values are those of the modules
`Langlands.Representation.NormalizedIntertwining.Basic` and
`Langlands.Representation.NormalizedIntertwining.Normalized`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.11, printed p. 640, the assertions before the Proposition. For `π` unitary
  with a Whittaker model, `π ≅ δ_1[v_1] × ⋯ × δ_q[v_q]` with `v_1 ≥ ⋯ ≥ v_q`, a real
  segment `[a, b]` with `p = b - a + 1` and `w` the longest element of `S_p`, the operator
  `N(w, π[b] ⊗ ⋯ ⊗ π[a], 0)` is defined. Its image `J(π, a, b)` is irreducible (MW refer to
  Jacquet [J], Proposition 2.2) and isomorphic to
  `J(δ_1, v_1 + a, v_1 + b) × ⋯ × J(δ_q, v_q + a, v_q + b)`. MW prove these assertions in
  the course of the proof of the Proposition of §I.11. `J(δ, a, b)` is the irreducible
  quotient of `δ[b] × ⋯ × δ[a]` of §I.5, printed p. 612.
- H. Jacquet, *On the residual spectrum of GL(n)*, in: Lie Group Representations II,
  Lecture Notes in Math. 1041 (1984), Proposition 2.2, as cited by MW.

## Remarks

- MW's segment has `b - a ∈ ℕ`; here `b = a + k`. The ordering `v_1 ≥ ⋯ ≥ v_q` is MW's
  normalization and costs nothing, since the product of the `δ_l[v_l]` is irreducible.
- The statement asserts the isomorphism for every choice of the heads `J_l`, which are
  unique up to isomorphism.
- This module states the property and does not prove it.
