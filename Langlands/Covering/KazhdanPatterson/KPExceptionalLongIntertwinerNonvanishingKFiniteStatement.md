# Nonvanishing of the normalized long intertwiner on compact-finite sections

`Langlands.KazhdanPatterson.KPExceptionalLongIntertwinerNonvanishingKFiniteStatement`
states that every exceptional residue of the long intertwining operator on the
archimedean compact-finite section space is nonzero on some section of that space.
This module states the result. It makes no assertion of existence of a continuation or a residue.

## Section space and cover

`KPExceptionalLongIntertwinerNonvanishingKFiniteProperties D c hOpen hπ hA σ hσ ε μ`
uses restricted-product cocycle data `D` over a number field `K`, coefficient group
`A` killed by the positive integer `n`, parameter `c`, rational lift `σ`, coefficient
character `ε` and additive measure `μ`. The local covers are topological groups,
their projections are local homeomorphisms and almost all lifted levels are open.
For an admissible exceptional quasicharacter `ω` of `kpPowerCenterPreimage D c`
with real exponent `l`, set

`S = kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω`.

By `KPCoverBorelAutomorphy`, this consists of those smooth inducing sections in
`kpEisensteinSections` whose right translates by the full preimage of the standard
archimedean compact subgroup span a finite-dimensional complex space.

The main statement specializes this predicate to the number field cover of `GL_r(𝔸_K)`
with a primitive `n`th root in `K`, using `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`
and `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`. It retains the centrality,
Steinberg character, level, splitting, Hilbert symbol and torus injectivity hypotheses
of `KPExceptionalLongIntertwinerNonvanishingStatement`. It takes every injective
`ε` on `μ_n(K)` and every additive Haar measure `μ` giving `𝔸_K/K` covolume one.

## The assertion

For each positive root `i < j`, take a root power Hecke character `χ i j` of `ω` and
its completed L-function `Λ i j` as in `HeckeCharacter.IsCompletedLFunction`.
Let `Iw` and `U ⊆ ℂʳ` satisfy the following two conditions.

* When `l + Re ν` is dominant in the sense of `IsKPEisensteinDominant`, for every
  `f ∈ S`, flat family `F` through `f`, cover element `g` and Iwasawa diagonal `t`
  of its projection, the intertwining integral of `F ν` at `g` for `w₀ = Fin.revPerm`
  equals `borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g`.
* For every `f ∈ S` and `g`, the function `ν ↦ Iw ν f g` satisfies `IsMeromorphicOn`
  with domain of holomorphy `U`.

For every `Ĩ` satisfying `IsKPExceptionalResidue D S Λ Iw U Ĩ`, there exists
`f ∈ S` with `Ĩ f ≠ 0` as a function. The residue property means that for all
`f ∈ S` and `g` the limit of

`(∏_{i<j} Λ i j (n * (ν i - ν j)))⁻¹ * Iw ν f g`

as `ν → 0` in `U` through points of analyticity of the indicated factors is `Ĩ f g`.
The ambient arguments of `Iw` and `Ĩ` remain arbitrary complex-valued functions on
the cover. Only their restrictions to `S` enter the hypotheses and conclusion.
No bound on `r` is imposed. The product over an empty root system is one.

## Origin

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
§II.1, p. 110 (Proposition II.1.2 and the last display) gives the intertwining integral
and its factorization in the second realization. Pages 113–114 define exceptional
characters and the normalized limit. We use the completed L-functions of the smooth
Library statement, with the complex-place convention explained in
`KPExceptionalGlobalKernelStatement`. A fixed nonzero change of scalar does not
affect nonvanishing.

This compact-finite formulation is derived from the factorization method. One needs
a test section with nonzero normalized image and finite-dimensional compact orbit span.
The smooth existential conclusion alone does not give that witness. The formulation
also permits continuation data supplied only on `S`.
