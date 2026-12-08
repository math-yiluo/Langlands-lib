# Exchange of the sum over the rational torus with the Jacquet integral

In Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHES 59 (1984), §II.2, the Whittaker
coefficient of the Eisenstein series of a section \(f_0(g) = \sum_t f(\sigma(t) g)\) is computed by
unfolding to an integral over \(N(\mathbb A_K)\) and then exchanging the sum over the rational torus
with that integral. The unfolding is `kpBorelWhittakerCoefficient_kpEisensteinSeries_flatBorelFamily`
(module `KPFlatWhittakerUnfolding`). This module justifies the exchange when \(f\) is a pure tensor
whose local factors are \(1\) on the lifted levels outside a finite set \(S\) of places and which is
right invariant under the lifted levels away from \(S\), using the domination
`exists_tsum_enorm_flatBorelFamily_le_of_pureTensor` (module `KPStarSectionDomination`).

Notation: \(E\) is a topological group with a homomorphism \(p : E \to \mathrm{GL}_r(\mathbb A_K)\)
and \(s : \mathrm{GL}_r(K) \to E\); `U : UnipotentLiftFamily p s` lifts the adelic unipotent radicals;
\(w_0\) = `Fin.revPerm` is the long Weyl element and \(P_{w_0}\) = `permGL K Fin.revPerm` its
permutation matrix; for \(Y\) in \(\mathbb A_K^{\mathrm{inv}(w_0^{-1})}\) (`permutationInversions`),
\(\tilde n(Y)\) = `borelUnipotentLift U (weylInversionMatrix Fin.revPerm Y)`;
\(\bar\psi(Y) = \psi(-\sum_i Y_{i,i+1})\) (`simpleRootEntrySum`); `iwasawaWeight K r s g` is
\(\mathrm{weight}_s(g) = \prod_i \lVert g\rVert_i^{s_i}\) for the Iwasawa norms of \(g\);
\(\rho\) = `borelRho r`; \(f_\nu\) = `flatBorelFamily p f ν`. The Jacquet integrand
`kpJacquetIntegrand U ψ f η Y` is \(f(\eta\, s(P_{w_0})^{-1}\, \tilde n(Y))\,\bar\psi(Y)\).

## Definition

- `kpJacquetIntegral U μ ψ f η` is the Bochner integral
  \(\int f(\eta\, s(P_{w_0})^{-1}\, \tilde n(Y))\,\bar\psi(Y)\,dY\) of `kpJacquetIntegrand U ψ f η`
  for the product measure `Measure.pi fun _ => μ` of a measure \(\mu\) on the Borel sets of
  \(\mathbb A_K\). As for every Bochner integral, its value is \(0\) when the integrand is not
  integrable.

## Results

- `continuous_weylInversionMatrix`: for every permutation \(w\), the matrix with entries \(Y\) at the
  inversions of \(w^{-1}\) and \(0\) elsewhere depends continuously on \(Y\).
- `continuous_borelUnipotentLift_weylInversionMatrix`: for a topological group \(E\),
  \(Y \mapsto\) `borelUnipotentLift U (weylInversionMatrix w Y)` is continuous.

The remaining results concern the number field cover of a cocycle datum `D` over
`adelicTameLinearLevel` with a finite coefficient group \(A\) (`[Finite A]`), the adelic topology
`D.adelicTopology`, local topologies with `hOpen` and `hπ`, `hA : ∀ a, a ^ n = 1`, a lift \(\sigma\)
with \(p \circ \sigma\) the inclusion of rational points (`hσ`), \(p\) = `kpNumberFieldAdelicProjection D`,
\(U\) = `kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ`, and a Haar measure \(\mu\) of
covolume one (`IsCovolumeOneAdeleHaar μ`).

- `integrable_iwasawaWeight_weylInversion`: if \(l\) satisfies `IsKPEisensteinDominant l`, then
  \(Y \mapsto \mathrm{weight}_{l+\rho}(p(\sigma(P_{w_0})^{-1}\,\tilde n(Y)))\) is integrable.
- `integral_tsum_kpJacquetIntegrand`: let \(F\) be continuous, \((\eta_i)_{i \in \iota}\) a family in
  the cover with \(\iota\) countable, \(l\) with `IsKPEisensteinDominant l`, and \(\psi\) a continuous
  character of \(\mathbb A_K\). If there is \(M \in [0,\infty)\) with
  \(\sum_i \lVert F(\eta_i x)\rVert \le M\,\mathrm{weight}_{l+\rho}(p(x))\) for all \(x\), then every
  `kpJacquetIntegrand U ψ F (η i)` is integrable and
  \[ \int \sum_i \text{`kpJacquetIntegrand U ψ F (η i) Y`}\,dY =
  \sum_i \text{`kpJacquetIntegral U μ ψ F (η i)`}. \]

On the number field cover \(D_0\) = `kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` (namespace
`WeilHilbertSymbol`, under `hcoeff`), with `[CompactSpace (AdeleQuotient K)]`:

- `kpBorelWhittakerCoefficient_kpEisensteinSeries_eq_tsum_kpJacquetIntegral`: assume
  - \(\varepsilon\) is an injective character of the roots of unity,
    `IsKPEisensteinCharacter D₀ c σ ε ω` and `IsKPEisensteinExponent D₀ c ω l`;
  - \(H\) satisfies `IsKPLocalMaximalAbelianFamily D₀ H`, and \(\omega'\) is a character of
    `kpAdelicLocalProduct D₀ H` with \(\omega'(m) = \omega(m)\) on `kpPowerCenterPreimage D₀ c`;
  - \(f_0 \in\) `kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω`, and \(f\) lies in
    `borelInducedFunctions p U (kpAdelicLocalProduct D₀ H) hB ω'`;
  - \(f_0(g) = \sum_\tau f(\sigma(\mathrm{diag}(t_\tau))\,g)\) for all \(g\), the sum over
    \(\tau \in (K^\times)^r/\)`kpRationalPowerCenterTorus D₀ c σ` with representatives
    \(t_\tau\) = `Quotient.out τ`;
  - \(S\) is a finite set of places, \(f(\text{coverMap}(x)) = \prod^{f}_v F_v(x_v)\) for local
    functions \(F_v\) with \(F_v = 1\) on `(D₀).liftedLevel v` for \(v \notin S\), and \(f\) is right
    invariant under `(D₀).liftedLevelAway S`;
  - \(\nu \in \mathbb C^r\) with `IsKPEisensteinDominant fun i => l i + (ν i).re`;
  - \(\psi\) is a continuous character of \(\mathbb A_K\), trivial on \(K\) and nontrivial.

  Then every `kpJacquetIntegrand U ψ f_ν (σ (diag t_τ))` is integrable, and
  \[ W_\psi(E(f_{0,\nu}))(1) = \sum_\tau \text{`kpJacquetIntegral U μ ψ f_ν (σ (diag t_τ))`}, \]
  where \(W_\psi(E(f_{0,\nu}))(1)\) is
  `borelWhittakerCoefficient U ψ (kpEisensteinSeries D₀ σ (flatBorelFamily p f₀ ν)) 1`.

## Proofs

**Continuity.** Each entry of `weylInversionMatrix w Y` is a coordinate of \(Y\) or \(0\).
`borelUnipotentLift` is the product over the columns \(j\) of `borelColumnLift`, which applies the
continuous lift `U.lift` (`U.continuous_lift`) to the column of entries above the diagonal; finite
products of continuous maps are continuous (`continuous_list_prod`).

**Integrability of the weight.** Let \(\varphi\) = `flatBorelFamily p 1 (l+ρ)`, the flat family
through the constant function \(1\). By `flatBorelFamily_eq_borelIwasawaHeightCharacter` and
`norm_borelIwasawaHeightCharacter`, \(\lVert\varphi(x)\rVert = \mathrm{weight}_{l+\rho}(p(x))\). The
function \(\varphi\) is continuous (`continuous_flatBorelFamily`), invariant on the left under
\(\sigma\) of the rational Borel subgroup (`flatBorelFamily_rational_borel_mul`), and invariant under
the unipotent lifts (`isBorelInducedLaw_of_isFlatBorelFamily`, starting from the law of the constant
function for the trivial subgroup and the trivial character). Its Eisenstein series has summable
majorants (`exists_kpEisensteinSummableMajorant_of_sphericalBound` with bound constant \(1\)). With the
continuous splitting of the unipotent radical (`borelUnipotentSplitting`,
`continuous_borelUnipotentSplitting`, `isCompatibleBorelLift_splitting`),
`borelConstantTerm_genuineEisensteinSeries` makes the intertwining integrand of \(\varphi\) at \(w_0\)
and \(x = 1\), \(Y \mapsto \varphi(\sigma(P_{w_0})^{-1}\tilde n(Y))\), integrable. Its norm is the
weight in the statement.

**Termwise integration.** Each Jacquet integrand is continuous, hence a.e. strongly measurable, and
since \(\lvert\bar\psi\rvert = 1\) its norm is \(\lVert F(\eta_i\,\sigma(P_{w_0})^{-1}\tilde n(Y))\rVert\).
By `lintegral_tsum` and the hypothesis at \(x = \sigma(P_{w_0})^{-1}\tilde n(Y)\),
\[ \sum_i \int \lVert \text{integrand}_i\rVert \le M \int \mathrm{weight}_{l+\rho}(p(\sigma(P_{w_0})^{-1}
\tilde n(Y)))\,dY < \infty \]
by the integrability of the weight. Every term is therefore finite (each integrand is integrable),
and `integral_tsum` exchanges sum and integral.

**The Whittaker coefficient.** `kpBorelWhittakerCoefficient_kpEisensteinSeries_flatBorelFamily`
(applied to the flat family `flatBorelFamily p f₀`, with \(\nu\) in `kpEisensteinConvergenceSet l`)
writes \(W_\psi(E(f_{0,\nu}))(1)\) as the integral of `kpJacquetIntegrand U ψ f₀_ν 1`. By
`flatBorelFamily_eq_tsum_rational_borel_mul` (each \(\mathrm{diag}(t_\tau)\) lies in the rational Borel
subgroup, `diagonalMatrixUnits_mem_singletons_parabolic`), \(f_{0,\nu}(g) =
\sum_\tau f_\nu(\sigma(\mathrm{diag}(t_\tau))\,g)\), and multiplying by \(\bar\psi(Y)\) inside the sum
(`tsum_mul_right`) turns the integrand at \(1\) into the sum of the integrands at
\(\sigma(\mathrm{diag}(t_\tau))\). The quotient of \((K^\times)^r\) is countable because \(K\) is
(`numberField_countable`), \(f_\nu\) is continuous since \(f\) is, and
`exists_tsum_enorm_flatBorelFamily_le_of_pureTensor` (with \(\omega(\iota(a)) = \varepsilon(a)\) from
`IsKPEisensteinCharacter`) gives the bound by \(M\,\mathrm{weight}_{l+\mathrm{Re}\,\nu+\rho}\). Then
`integral_tsum_kpJacquetIntegrand`, with exponent \(l + \mathrm{Re}\,\nu\), concludes.
