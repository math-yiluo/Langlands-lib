# Proof of the unfolding of the Whittaker coefficient of the Kazhdan–Patterson Eisenstein series

`kpEisensteinWhittakerUnfolding` proves `KPEisensteinWhittakerUnfolding` (module
`Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerStatement`) for the field and
coefficient universes of the statement. In the range of absolute convergence,

    ∫_{N(K) \ N(𝔸_K)} E(n, f) ψ̄(n) dn = ∫_{N(𝔸_K)} f(σ(w₀)⁻¹ ñ(Y)) ψ̄(∑ᵢ Y_{i,i+1}) dY,

and the right-hand integrand is integrable. This is Kazhdan and Patterson, *Metaplectic forms*,
§II.2, printed p. 120.

## The cover

The proof gives the adelic extension `D.cocycle.Extension` the topology `D.adelicTopology`. It
is a topological group (`D.adelic_isTopologicalGroup`) with projection
`p = kpNumberFieldAdelicProjection D`. The projection has these properties:

- it is surjective (`kpNumberFieldAdelicProjection_surjective`);
- it is a local homeomorphism (`kpNumberFieldAdelicProjection_isLocalHomeomorph`);
- its kernel is central (`kpNumberFieldAdelicProjection_ker_commute`);
- its kernel is killed by `n` (`kpNumberFieldAdelicProjection_ker_pow`, since `A` is).

`weaklyLocallyCompactSpace_of_isLocalHomeomorph`: a space with a local homeomorphism to a locally
compact space is weakly locally compact. A point has a chart `e` around it. A compact
neighbourhood `C` of its image inside the chart's target pulls back under `e.symm` to a compact
neighbourhood of the point. With `AdelicGL` locally compact, this gives the compact
neighbourhoods of the cover.

## The lifts

The unipotent lift family is `U = kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ`, the family
named in the statement. The lift of `N(𝔸_K)` is the canonical splitting
`borelUnipotentSplitting` (module `Langlands.Covering.GenuineBorelUnipotentSplitting`). It is a
lift over the inclusion with these properties:

- it is compatible with the block lifts of `U` (`isCompatibleBorelLift_splitting`);
- it is continuous (`continuous_borelUnipotentSplitting`, from the local homeomorphism);
- it equals `σ` on `N(K)` (`borelUnipotentSplitting_rational`).

## The section

For `f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω`, membership in the induced functions
(`mem_borelInducedFunctions`) gives continuity of `f` and left invariance under the lifted adelic
block radicals. `kpEisensteinSectionsBorelInvariance` gives left invariance under `σ` of the
rational Borel subgroup. `kpEisensteinAbsoluteConvergence` gives the majorants
`HasSummableBorelMajorants σ f`, under the dominance hypothesis on the exponent.

## The two conclusions

1. Integrability: part 1 of `borelConstantTerm_genuineEisensteinSeries` at `w = Fin.revPerm`,
   `g = 1`. The integrand `borelIntertwiningIntegrand U Fin.revPerm f 1` is the statement's
   integrand `Y ↦ f(σ(P_{w₀})⁻¹ ñ(Y))`.
2. The identity: `borelWhittakerCoefficient_genuineEisensteinSeries` (module
   `Langlands.Covering.KazhdanPatterson.BorelWhittakerEisensteinUnfolding`) at `g = 1`. It is
   `kpPlaceSetWhittakerIntegral U μ ψ Set.univ f 1` after `Measure.restrict_univ`.

## Sources

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
DOI 10.1007/BF02698770, §II.2, printed p. 120 (PDF p. 87).
