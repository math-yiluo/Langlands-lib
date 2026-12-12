# The kernel of the exceptional residue on compact-finite sections

`KPExceptionalGlobalKernelKFiniteStatement` formulates the constant term and kernel comparison
of `KPExceptionalGlobalKernelStatement` for sections finite under the archimedean compact
subgroup. Its hypotheses on the two continued families also use this smaller space. Thus one
can apply the statement with continuation data specified only on compact-finite sections.
This module states the comparison and does not prove it.

## Cover and sections

The global proposition uses the same number field, cover and rational splitting as
`KPExceptionalGlobalKernelStatement`. For a number field `K` with compact `𝔸_K / K`, a positive
`n` with a primitive `n`-th root in `K`, a rank `r` and an integer `c`, the data `hc, ρ, J, hJ,
s, hs` define the cover `D` by `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`. The symbol
condition `hcoeff` and injectivity `hTor` enter the rational lift `σ`. The local extensions are
topological groups with locally homeomorphic projections and open lifted levels at almost all
places. The statement quantifies over every injective character `ε` of `rootsOfUnity n K` into
`ℂˣ` and every additive Haar measure `μ` giving `𝔸_K / K` volume one.

`KPExceptionalGlobalKernelKFiniteProperties` gives the comparison for specified restricted
product data, coefficient group killed by `n`, lift, coefficient character and measure. The
global proposition applies these properties to the data just described. Write `E` for the cover.
Given an Eisenstein character `ω` of `kpPowerCenterPreimage D c` with exponent `l`, assume
`IsKPAdelicExceptionalCharacter D c ω`. Use the set

```
S = {f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω |
       IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f}.
```

The extra condition means that the right translates by the full preimage of the standard
compact subgroup at infinity span a finite-dimensional complex vector space. All operators
still take functions on `E` as inputs. Membership in `S` specifies exactly where their values
enter the comparison.

## Families and limits

Let `χ i j` for `i < j` be root power Hecke characters of `ω` and `Λ i j` their completed
L-functions. Let `Eis` and `Iw` be two families indexed by `ν ∈ ℂʳ`, with a common domain `U`.
For every `f ∈ S` and `g ∈ E` the two scalar functions of `ν` must satisfy `IsMeromorphicOn`
with domain of holomorphy `U`. In the chamber where the consecutive differences of `l + Re ν`
are greater than one, each flat Borel family `F` through `f ∈ S` must satisfy

* `Eis ν f = kpEisensteinSeries D σ (F ν)`,
* `I_{w₀}(F ν)(g) = borelHeightCharacter (ν ∘ Fin.rev) t · Iw ν f g` for every Iwasawa
  diagonal `t` of the projection of `g`.

Here `w₀ = Fin.revPerm` and `I` uses the lifted unipotent family and `μ`. For either family `A`,
`IsKPExceptionalResidue D S Λ A U B` requires the pointwise limit

\[
 B(f)(g)=\lim_{\nu\to0}\left(\prod_{i<j}\Lambda_{ij}(n(\nu_i-\nu_j))\right)^{-1} A(\nu,f)(g)
 \qquad(f\in S,\ g\in E).
\]

The limit runs through `ν ∈ U` where each `Λ i j` is analytic at its displayed argument.
The comparison asserts existence of such an `Ĩ` for `Iw`. For **every** pair of residues `θ` of
`Eis` and `Ĩ` of `Iw` and every `f ∈ S` it asserts

1. The Borel constant term of `θ f`, using `kpNumberFieldUnipotentLiftFamily`, equals `Ĩ f`
   as a function on `E`.
2. If `h ∈ E` and `R(h) f ∈ S`, then `Ĩ (R(h) f) = R(h) (Ĩ f)`, where `R(h) f (g) = f (g h)`.
3. `θ f = 0` if and only if `Ĩ f = 0`.

The translate hypothesis in (2) ensures that the limit defining the left side applies there.
No invariance of `S` under arbitrary right translations is assumed. The comparison does not
assert existence of the given continuations or of `θ`.

## Origin

Kazhdan and Patterson, [*Metaplectic forms*](https://doi.org/10.1007/BF02698770), §II.1,
pp. 113–114, identify the constant term with the normalized long term using Proposition II.1.2.
The proof of Theorem II.2.1 on p. 118 compares kernels. The formulation here extracts these
global assertions on the compact-finite domain, without the local tensor product identification.
As in `KPExceptionalResidueStatement`, the completed functions use Tate's normalization. With
`r₂` complex places, the two operators in the paper are each `π^{-r₂ r(r-1)/2}` times the
corresponding limit here. This common nonzero factor preserves the three comparisons.
