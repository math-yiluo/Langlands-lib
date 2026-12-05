# Local Godement–Jacquet gamma factors of the irreducible summands of `L²([G'])`

Module `Langlands.Automorphic.DivisionMemberGammaExistsProof`, namespace
`Langlands.Automorphic.DivisionHeckeClass`. The theorem `divisionMemberGammaExists` proves
`DivisionMemberGammaExistsStatement` (module `Langlands.Automorphic.DivisionMemberGammaExistsStatement`).

## The result

Let `A` be a central division algebra of dimension `(r + 1)²` over a number field `E`, with unit
group scheme `G' = Aˣ`, and let `T` be an irreducible closed invariant subspace of `L²([G'])`.
For every finite place `w` of `E` and every nontrivial unitary additive character `ψ` of `E_w`,
there are a nonzero rational function `gam` of `q_w^(-s)` and an additive Haar measure on
`B = E_w ⊗[E] A` such that `gam` satisfies Godement–Jacquet's local functional equation for the
zeta integrals of the member coefficients of `T` at `w` (`IsMemberGammaFactor`, module
`Langlands.Automorphic.DivisionMemberGammaFactor`). As there, the functional equation is required
of shifted zeta integrals that converge absolutely on a right half-plane and have the given
rational continuations, wherever the continuations and `gam` are defined.

## The proof

The proof is one application of `divisionMemberGammaExistsReduction` (module
`Langlands.Automorphic.DivisionMemberGammaExistsReduction`), which proves that
`SimpleAlgebraGammaExistsStatement` and `DivisionMemberLocalComponentStatement` together imply
`DivisionMemberGammaExistsStatement`. The two premises are supplied by the following theorems.

- `simpleAlgebraGammaExists` (module `Langlands.Automorphic.SimpleAlgebraGammaExistsProof`)
  proves `SimpleAlgebraGammaExistsStatement`. For a finite extension `F` of `ℚ_p`, a central
  simple `F`-algebra `B` of dimension `n²`, a nontrivial unitary additive character `ψ` of `F`
  and an irreducible admissible representation `π` of `Bˣ`, it gives a nonzero rational gamma
  factor (`IsSimpleGammaFactor`) and an additive Haar measure on `B` for the coefficients of `π`
  extended by zero to `B`. That module treats separately the case in which `B` is isomorphic to
  `M_n(F)` and the case in which it is not.
- `divisionMemberLocalComponent` (module `Langlands.Automorphic.DivisionMemberLocalComponentProof`)
  proves `DivisionMemberLocalComponentStatement`. For `T` and `w` as above, it gives one
  irreducible admissible representation `π` of `Bˣ` such that the restrictions to `Bˣ` of all
  member coefficients of `T` at `w` lie in `biSmoothMatrixCoefficients π`.

Inside the reduction, `B` is central simple of dimension `(r + 1)²` over the completion `E_w`,
which is a finite extension of `ℚ_p` for the residue characteristic `p` of `w`. The first theorem,
applied to `B`, `ψ` and the representation `π` of the second, gives `gam` and the Haar measure.
Every member coefficient of `T` at `w` vanishes off `Bˣ` and restricts on `Bˣ` to a coefficient
of `π`. So the same `gam` and measure give `IsMemberGammaFactor` for `T`.

## Sources

- R. Godement and H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
  260, Springer, 1972, §3, Theorem 3.3, printed pp. 30–31. Parts (2) and (4) give the rational
  continuation of the zeta integrals and the multiplier of the functional equation used in
  `SimpleAlgebraGammaExistsStatement`. Retained source `godement-jacquet-1972-zeta-simple-algebras`,
  SHA-256 `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568`.
- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations, with a view toward
  trace formulae*, Graduate Texts in Mathematics 300, Springer, 2024: Theorem 5.7.1 (Flath),
  printed p. 152, and Theorems 6.6.1 and 6.6.2, printed pp. 170–171. These results describe the
  local components of an irreducible summand of `L²([G'])`. The proof of
  `divisionMemberLocalComponent` obtains the coefficient containment it needs by a Hilbert-space
  argument instead. Retained source `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
