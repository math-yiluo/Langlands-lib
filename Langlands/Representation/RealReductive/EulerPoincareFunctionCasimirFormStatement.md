# Euler–Poincaré functions from the trace Casimir form

Module: `Langlands.Representation.RealReductive.EulerPoincareFunctionCasimirFormStatement`,
namespace `Langlands.RealReductive`.

This file states an implication and does not prove it.

## Statement

`EulerPoincareFunctionCasimirFormStatement R` (universes `u, v, w, w₂`, the same as those of
`EulerPoincareFunctionReductionStatement`), for a linear real reductive group `R` with a Borel
measurable structure on `G` (as the subgroup `⊤`):

> If `TraceCasimirFormStatement R` and `CartanTubeNeighborhoodStatement R` hold, then
> `EulerPoincareFunctionReductionStatement R` holds.

The two hypotheses are facts about the Casimir forms of `R` (module `CasimirMultiplier`):

- `TraceCasimirFormStatement R`: there is a Casimir form `B` (symmetric, `Ad(G)`-invariant,
  negative definite on `𝔨₀`, positive definite on `𝔭`) whose form is the involution-invariant
  trace form `β(X, Y) = Tr(L_{X Y}) + Tr(L_{Y† X†})` on `𝔤 = R.lieAlgebra`, where `†` is the
  Cartan involution `R.dagger`.
- `CartanTubeNeighborhoodStatement R`: for every Casimir form `B` and every neighbourhood `W` of
  `K` there is `ε > 0` such that the Cartan tubes `R.cartanTube B r` with `|r| < ε` lie in `W`.

The conclusion `EulerPoincareFunctionReductionStatement R` says: if the Casimir multipliers exist
(`KFiniteMultiplierStatement`), the Euler–Poincaré principle holds
(`EulerPoincarePrincipleStatement`) and `G` is of inner type (`R.IsInnerType`), then for every
finite-dimensional continuous representation `F` of `G` with Harish-Chandra module, every Haar
measure `μ` on `G` and every neighbourhood `W` of `K` there is a smooth, compactly supported,
bi-`K`-finite `f : G → ℂ` with support in `W` such that `π(f)` is trace class with trace
`ep(𝔤, K; π ⊗ F)` for every admissible Hilbert representation `π` whose Harish-Chandra module
has finite length.

## Where the hypotheses enter

The construction is that of Labesse (1991, Proposition 12) and Clozel (1991, Proposition 3.7):
`f = (μ_F)_α`, the Euler–Poincaré measure `μ_F = h dk` on `K` regularized by a Casimir multiplier
`α` of small radius whose transform is `1` at the Casimir eigenvalues of `F`. In the Library this
construction goes through `KFiniteMultiplierStatement`, and the two hypotheses supply what that
statement asks for.

- `KFiniteMultiplierStatement` is stated for a Casimir form `B`, a basis `Y` of `𝔤` adapted to
  `B`, and the hypothesis that the Casimir element `R.casimir Y s` lies in the centre of
  `U(𝔤_ℂ)`. The Library proves centrality for bases orthonormal for the trace form
  (`RealReductiveGroup.casimir_mem_envelopingCenter`, module `CasimirElement`), and such bases
  exist (`RealReductiveGroup.exists_adapted_orthonormal_basis`). A Casimir form whose form is
  the trace form, as `TraceCasimirFormStatement` provides, makes such a basis adapted to `B`
  (`RealReductiveGroup.CasimirForm.isAdaptedBasis_of_lieTraceForm`).
- Clause (M3) of `KFiniteMultiplierStatement` puts the support of the regularized function in a
  Cartan tube `R.cartanTube B r` whose radius is the radius of the multiplier. To place the
  support in the given neighbourhood `W` of `K`, the radius must be so small that the tube lies
  in `W`, which `CartanTubeNeighborhoodStatement` provides.

Mathematically both hypotheses are standard. The trace form of a linear reductive group, made
invariant under the Cartan involution, is an `Ad(G)`-invariant symmetric form, negative definite
on `𝔨₀` and positive definite on `𝔭` (Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., §VII.2,
the form `B(X, Y) = Re Tr(XY)` for a group of matrices stable under conjugate transpose). The
Cartan tubes `K exp(𝔭_r)` form a neighbourhood basis of `K` as `r → 0` because `K` is compact and
`(k, X) ↦ k exp X` is a homeomorphism `K × 𝔭 → G` (the Cartan decomposition).

## Use

`EulerPoincareFunctionCasimirFormStatement` makes the inputs of the construction explicit
beyond the hypotheses of `EulerPoincareFunctionReductionStatement`. Together with proofs of
`TraceCasimirFormStatement R` and `CartanTubeNeighborhoodStatement R` it gives
`EulerPoincareFunctionReductionStatement R`.

## Sources

- J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991):
  Proposition 4, p. 611 (multipliers applied to measures `h dk` on `K`), Proposition 12
  and its proof, pp. 615–616.
- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991): proof of Proposition 3.7,
  pp. 114–115.
- A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Birkhäuser (2002), §VII.2
  (reductive groups, the form `B` and the Cartan decomposition).
