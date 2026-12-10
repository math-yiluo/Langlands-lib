# Reduction of the vanishing of residues of pure tensors with a factor in the local kernel

The module `Langlands.Covering.KazhdanPatterson.KPThetaPlaceKernelSectionsReduction` proves that
`KPThetaPlaceKernelSectionsStatement` (module
`Langlands.Covering.KazhdanPatterson.KPThetaPlaceKernelSectionsStatement`) follows from two other
statements of the Library:

- `KPExceptionalGlobalKernelStatement` (module
  `Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelStatement`), the global form of
  Theorem II.2.1 of Kazhdan and Patterson: for a continued long intertwining integral with a
  domain of holomorphy, there is a normalized long intertwining operator `Ĩ_{w₀}` (a limit of the
  continued integral in the sense of `IsKPExceptionalResidue`), and on `𝓕₀(ω)` a residue `θ` of
  the Eisenstein series vanishes exactly where `Ĩ_{w₀}` does;
- `KPEisensteinContinuationStatement` (module
  `Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationStatement`), which supplies such a
  continued long intertwining integral `M_{w₀}` and its domain.

The module does not prove either input. Its main results are
`kpThetaPlaceKernelSectionsStatement_of_inputs` and the proposition
`KPThetaPlaceKernelSectionsReduction` (the implication
`KPExceptionalGlobalKernelStatement → KPEisensteinContinuationStatement →
KPThetaPlaceKernelSectionsStatement`, all at one universe), proved by
`kpThetaPlaceKernelSectionsReduction`.

Notation is that of `KPThetaPlaceKernelSectionsStatement.md`: `D₀` is the number field cover
`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`, `σv` its local cocycle at a
finite place `v` in the coordinates of `WeilHilbertSymbol.kpFinitePlaceLocalCocycle`, `Φv` the
isomorphism `WeilHilbertSymbol.kpFinitePlaceCoverEquiv` from the local factor of `D₀` at `v` onto
the cover of `σv` (its inverse carries the cover of `σv` to the local factor), `j_v` the
embedding `WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`, `𝓕_*(ω')` the induced functions and
`𝓕₀(ω)` the Eisenstein sections.

## Results

- `kpLocalLongIntertwiningIntegral_of_rank_zero`: for `GL_0` the local long intertwining integral
  `kpLocalLongIntertwiningIntegral` is the identity.
- `KPPrincipalSeriesCharacter.eq_zero_of_scalarValue_eq_comp`: a vector of the principal series
  whose scalar value function is `φ ∘ e` with `φ = 0` is zero.
- `tsum_apply_left_mul_rightTranslation`, `exists_linearMap_tsum_left_mul`: if a linear map `L`
  intertwines a representation `ρ` with right translation through a homomorphism `j`, then so does
  `x ↦ (g ↦ ∑' q, L x (a q * g))`; when each of these sums has finitely many nonzero terms, the map
  is linear.
- `HasKPIntertwiningIntegral.apply_eq_zero_of_integral_eq_zero`: an intertwiner given by the
  intertwining integral kills a vector whose scalar values `ψ` have vanishing integrals
  `y ↦ ∫ ψ(g⁻¹ a y) dμ(a)`.
- `exists_placeIntertwiner_of_pureTensor`: for a pure tensor `f(coverMap y) = ∏ᶠ_w Ψ_w(y_w)` in an
  induced space over a general restricted product of covers and a point `b` with `Ψ_v(b_v) ≠ 0`,
  the map `x ↦ Ψ_v(b_v)⁻¹ · placeIntertwiner … f (Φ b_v) x` (module
  `Langlands.Covering.KazhdanPatterson.KPPlaceSplitIntertwiners`) is linear, intertwines the
  principal series with right translation through `j_v ∘ Φ⁻¹`, and sends `x` to the pure tensor
  with the factor at `v` replaced by `S_x ∘ Φ`, `S_x` the scalar value function of `x`; this
  pure tensor is right invariant under the lifted levels away from `S ∪ {v}`.
- `exists_scalarValue_eq_comp_kpFinitePlaceCoverEquiv_symm`: every
  `φ ∈ kpLocalInducedFunctions D₀ hA (.inl v) Hv χ` is `S_x ∘ Φv` for a vector `x` of the principal
  series of inducing data `P` carried into `Hv` by `Φv⁻¹` with `δ^{1/2} · ω_P = χ ∘ Φv⁻¹`.
- `exists_rightTranslationIntertwiner_of_pureTensor`: for a pure tensor `f ∈ 𝓕_*(ω')` and such
  inducing data `P`, there is a linear map `T` from the principal series of `P` to `𝓕₀(ω)`,
  intertwining it with right translation through `j_v`, such that `T x` is the sum over the
  rational torus of a pure tensor `f' ∈ 𝓕_*(ω')` with the factor at `v` replaced by `S_x ∘ Φv`.
- `integral_kpInversionMeasure_eq_zero_of_kpLocalLongIntertwiningIntegral`: if the long
  intertwining integral of `φ` vanishes identically, so does the integral of
  `a ↦ φ(Φv⁻¹(g_v⁻¹ a y))` over the intertwining subgroup of `σv` with its coordinate measure, for
  every `y`; here `g_v` is the lift `kpFinitePlaceLongWeylLift` of the longest permutation.
- `kpLongResidue_eq_zero_of_kpLocalLongIntertwiningIntegral_eq_zero`: in rank `m + 1`, if the scalar
  values of `x` are `φ ∘ Φv⁻¹` with `kpLocalLongIntertwiningIntegral D₀ hA v μv φ` identically zero
  for an additive Haar measure `μv`, then `Ĩ_{w₀}(T x) = 0`.
- `isKPExceptionalResidue_of_subset`: a limit in the sense of `IsKPExceptionalResidue` along
  a domain `U` is also one along every smaller domain.
- `kpThetaPlaceKernelSectionsStatement_of_inputs`, `KPThetaPlaceKernelSectionsReduction`,
  `kpThetaPlaceKernelSectionsReduction`: the reduction.

## Proof

Fix the data of `KPThetaPlaceKernelSectionsStatement`. `KPEisensteinContinuationStatement`, for
the Haar measure `adeleCovolumeHaar K` on `𝔸_K` (of covolume one,
`isCovolumeOneAdeleHaar_adeleCovolumeHaar`), gives a continuation `M_{w₀}` of the long
intertwining integral, meromorphic on a dense open set `U₀`, equal to the integral in the dominant
cone. On the dense open set `U ∩ U₀`, where both the Eisenstein series and `M_{w₀}` are
meromorphic (`IsMeromorphicOn.mono_of_isOpen_of_dense`), `KPExceptionalGlobalKernelStatement`
gives a normalized operator `Ĩ` with `θ f = 0 ↔ Ĩ f = 0` on `𝓕₀(ω)`, the residue `θ` along `U`
being also one along `U ∩ U₀` (`isKPExceptionalResidue_of_subset`).

The set `S₀` is the set of archimedean places, so that every place `w ∉ S ⊇ S₀` is a finite place
`v`. Let `f`, `Φ`, `μv` and `φ` be as in the statement. Since `f ≠ 0` and `D₀.coverMap` is onto,
there is a restricted family `b` with `f(coverMap b) ≠ 0`, hence `Φ_v(b_v) ≠ 0`
(`finprod_eq_zero`). The cover of `σv` receives a splitting `Dv` whose topology makes `Φv` a
homeomorphism from the local factor at `v`, with its given topology, onto the cover of `σv`
(`exists_kpFinitePlaceLocalSplitData_isHomeomorph`, module
`Langlands.Covering.KazhdanPatterson.KPLocalSplitDataOfTopology`), and the inducing data
`P = starPrincipalSeriesCharacter …` attached to `ω'` and the maximal abelian family `H` is
compatible with `χ_v` through `Φv` (`kpBorelHalfModulus_eq_borelHalfModulus`). Write
`φ = S_x ∘ Φv` (`exists_scalarValue_eq_comp_kpFinitePlaceCoverEquiv_symm`) and take `T` from
`exists_rightTranslationIntertwiner_of_pureTensor`. Then `f₀' = T x` and the pure tensor `f'` of
that lemma have the required form, the factor at `v` being `S_x ∘ Φv = φ`, and it remains to show
`θ(T x) = 0`, that is `Ĩ(T x) = 0`.

- If `r = 0`, the long intertwining integral is the identity
  (`kpLocalLongIntertwiningIntegral_of_rank_zero`), so `φ = 0`, `x = 0`
  (`KPPrincipalSeriesCharacter.eq_zero_of_scalarValue_eq_comp`), `T x = 0`, and `Ĩ 0 = 0` by the
  linearity of the normalized operator (`kpLongResidue_add_smul`, module
  `Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueLinearity`).
- If `r = m + 1`, `kpLongResidue_eq_zero_of_kpLocalLongIntertwiningIntegral_eq_zero` applies. Its
  proof transports the vanishing of `kpLocalLongIntertwiningIntegral` to the coordinates of `σv`
  (`integral_kpInversionMeasure_eq_zero_of_kpLocalLongIntertwiningIntegral`), so that the local
  long intertwiner `I` of `P` kills `x`
  (`HasKPIntertwiningIntegral.apply_eq_zero_of_integral_eq_zero`), and concludes with
  `kpLongResidue_eq_zero_of_hasKPIntertwiningIntegral` (module
  `Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueLocalFactorizationProof`), the local
  factorization of `Ĩ` at `v`.

The construction of `T` combines `exists_placeIntertwiner_of_pureTensor` with the sum over the
rational torus: `WeilHilbertSymbol.tsum_rationalTorus_mem_kpEisensteinSections_of_pureTensor`
(module `Langlands.Covering.KazhdanPatterson.KPRationalTorusSumPureTensor`) shows that this sum of
an induced pure tensor lies in `𝓕₀(ω)` and has finitely many nonzero terms at each point, so that
`exists_linearMap_tsum_left_mul` makes it a linear intertwining map. The pure tensor with one
factor replaced is described by the module
`Langlands.Covering.KazhdanPatterson.KPPlaceSectionPureTensor`.

## Relation to the source

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.2, p. 118, page 85 of
the PDF scan) regard `𝓕_*(ω')` as the restricted tensor product of the local principal series and
factor the composite `f ↦ f₀ ↦ θ(f₀)` through the tensor product of the local long intertwining
operators (Theorem II.2.1). The proof here follows that argument in the form of
`KPExceptionalGlobalKernelStatement`: `θ` and `Ĩ_{w₀}` have the same kernel on `𝓕₀(ω)`, and
`Ĩ_{w₀}` factors at `v` through the local long intertwining operator (§II.1, p. 114), which kills
the factor `φ` at `v`.

The ingredients of the proof divide as follows.

- From the source: the passage `f ↦ f₀(g) = ∑_t f(σ(t) g)` from `𝓕_*(ω')` to `𝓕₀(ω)` and the
  description of `f_*` by pure tensors `⊗_v f_{*,v}` of local principal-series vectors (§II.1,
  printed p. 109, PDF p. 76); the restricted tensor product `⊗_v V(ω'_v)` and the map `J` into
  `𝓕₀(ω)` (§II.2, printed p. 118, PDF p. 85); the residue, the normalized long operator and its
  local factorization (§II.1, printed pp. 113–114, PDF pp. 80–81).
- Derived in the Library, not in the source: the realization of "replace the factor at `v` of a
  pure tensor" by place sections through the local commutant (`placeSection`, module
  `KPPlaceSplitSections`, and `KPPlaceSectionPureTensor`); the finiteness of the torus sum of a
  pure tensor at each point (`KPRationalTorusSumPureTensor`), which makes `x ↦ T x` a linear
  intertwining map; the topology on the cover of `σv` matching that of the local factor
  (`KPLocalSplitDataOfTopology`); and the comparison of the two realizations of the local long
  intertwining integral, `kpLocalLongIntertwiningIntegral` on the local factor of `D₀` and the
  intertwining integral of `P` on the cover of `σv`
  (`integral_kpInversionMeasure_eq_zero_of_kpLocalLongIntertwiningIntegral`).
