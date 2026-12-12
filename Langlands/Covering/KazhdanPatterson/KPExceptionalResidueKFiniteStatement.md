# Exceptional residues on compact-finite sections

`Langlands.KazhdanPatterson.KPExceptionalResidueKFiniteStatement` states the existence,
automorphy and right equivariance of the exceptional residues for sections finite under the
archimedean compact subgroup. This module gives the statement only.

## Cover and section domain

`KPExceptionalResidueKFiniteProperties` uses the cover data of `KPExceptionalResidueProperties`.
Here `K` is a number field, `n` is positive, `r` is any natural number and `c` is an integer.
The restricted-product cocycle data `D` have commutative coefficients killed by `n`, local
topological group extensions with local homeomorphisms as projections, and open lifted levels
almost everywhere. Write `E` for the adelic extension, `σ` for the lift of the rational points
and `ε` for the character of the coefficients.

`KPExceptionalResidueKFiniteStatement` asserts these properties for
`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData` with
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` and every injective `ε` on `μ_n(K)`.
It retains all the hypotheses of [KPExceptionalResidueStatement](KPExceptionalResidueStatement.md),
including a primitive `n`-th root in `K`, centrality of the local Steinberg kernels, the local
coefficient maps and splittings with their integral and Hilbert-symbol conditions, and
injectivity of the torus quotient projection.

Take a genuine Eisenstein character `ω` with real exponent `l`, exceptional in the sense of
`IsKPAdelicExceptionalCharacter` (the simple root characters equal the idele norm). Let `S`
consist of the members `f` of `kpEisensteinSections D c σ hOpen hπ hA hσ ω` satisfying
`IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f`.
Thus the translates `g ↦ f(g k)` span a finite-dimensional complex space as `k` runs through
the full preimage of the standard archimedean compact subgroup, embedded with trivial finite
component. The compact factors are orthogonal at real places and unitary at complex places.

## Continuation and residue

Let `χ i j` be the positive root characters of `ω` and `Λ i j` their completed L-functions.
For `Eis` and a common parameter domain `U`, assume for each `f ∈ S` that

* in the dominant range `IsKPEisensteinDominant (l + Re ν)`, `Eis ν f` is the Eisenstein
  series of the value at `ν` of every flat Borel family through `f`, and
* for each `g ∈ E`, `ν ↦ Eis ν f g` satisfies `IsMeromorphicOn` with domain `U`, hence is
  holomorphic there with `U` open and dense in the parameter space.

The assertion gives a `θ` satisfying `IsKPExceptionalResidue D S Λ Eis U θ`. For each
`f ∈ S` and `g ∈ E` this means

\[
 \theta(f)(g)=\lim_{\nu\to0}
 \left(\prod_{i<j}\Lambda_{ij}\big(n(\nu_i-\nu_j)\big)\right)^{-1}
 \mathrm{Eis}(\nu,f)(g),
\]

through parameters in `U` where each factor is analytic at its indicated argument.
For **every** such `θ` and every `f ∈ S`, `θ f` is a smooth metaplectic form
(`IsKPSmoothMetaplecticForm D σ ε`). For every `h ∈ E` with `R(h) f ∈ S`, one has
`θ (R(h) f) = R(h) (θ f)`, where `R(h) φ (g) = φ (g h)`.

## Origin and scope

Kazhdan and Patterson, *Metaplectic forms* (1984), §II.1, pp. 108–113, describe the
inducing sections, continuation (Theorem II.1.3) and exceptional limit (p. 113).
The action on residues motivates the equivariance assertion (§II.2, p. 118).
The formula uses the same completed factors as `KPExceptionalResidueStatement`.
As explained on its page, the residue in the paper equals the displayed limit multiplied
by `π^{-r₂ r(r-1)/2}`, with `r₂` the number of complex places.

The section restriction is a derived formulation. In particular, both `Eis ν` and `θ`
have ambient type `(E → ℂ) → E → ℂ`, but their defining conditions leave values outside
`S` free. This explains the membership hypothesis on `R(h) f`. The statement makes no
assumption that arbitrary translations preserve compact finiteness. Since the continuation
hypotheses themselves only concern `S`, applying an assertion requiring continuation on
all smooth sections would first require an extension argument.
