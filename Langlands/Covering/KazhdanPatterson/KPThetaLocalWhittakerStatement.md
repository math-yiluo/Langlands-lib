# Local Whittaker functionals from a global Whittaker coefficient

The module `Langlands.Covering.KazhdanPatterson.KPThetaLocalWhittakerStatement` defines the
property `Langlands.KazhdanPatterson.KPThetaLocalWhittakerProperties` and states the proposition
`Langlands.KazhdanPatterson.KPThetaLocalWhittakerStatement`. The module states the proposition and
does not prove it.

## Setting

The setting is that of `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerCriteriaStatement`
and of `Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentStatement`, for the general
linear group of rank `r + 1`. `GeneralLinear m R` is the group of invertible `m × m` matrices,
and the cover of \(\mathrm{GL}_{r+1}\) is pulled back from a cover of \(\mathrm{SL}_{r+2}\), the
target of the Steinberg group of type \(A_{r+1}\).

### Global data

- `K` is a number field. The instance `[CompactSpace (AdeleQuotient K)]` records that
  \(\mathbb{A}_K/K\) is compact. `n` is a positive integer (`[NeZero n]`), and
  `hζ : (primitiveRoots n K).Nonempty` provides a primitive `n`-th root of unity in `K`. `r` is a
  natural number and `c` an integer, the twist parameter of Kazhdan and Patterson.
- For each place `v` of `K`, finite or infinite (`KTheory.NumberFieldPlace K`), let
  `K_v = placeCompletion K v`. The premise `hc v` asserts that the kernel of the projection
  `typeASteinbergProjection (r + 1) K_v` from the Steinberg group of type \(A_{r+1}\) over `K_v`
  onto \(\mathrm{SL}_{r+2}(K_v)\) is central.
- `ρ v` is a homomorphism from this kernel to `μ_n(K) = rootsOfUnity n K`. In
  `KPThetaLocalWhittakerProperties` the `ρ v` are arbitrary. Only `KPThetaLocalWhittakerStatement`
  ties them to the Hilbert symbol, through the premise `hcoeff` described below.
- `J v` is a subgroup of \(\mathrm{SL}_{r+2}(K_v)\). The premise `hJ` requires
  `J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v)`, the integral group
  \(\mathrm{SL}_{r+2}(\mathcal{O}_v)\), at every tame place, that is, at every finite place `w`
  with \(|n|_w = 1\) (`kpNumberFieldTamePlaces n`). At the other places `J v` is arbitrary.
- `s v : J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension` is a homomorphism into the
  pushout of the Steinberg central extension along `ρ v`. The premise `hs`,
  `(s v x).right = x`, says that `s v` splits this extension over `J v`.
- `D₀ = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` is the resulting cover
  of \(\mathrm{GL}_{r+1}(\mathbb{A}_K)\) with kernel `μ_n(K)`, built by
  `steinbergAdelicKPCocycleData`. Its factor at `v` is the cocycle on \(\mathrm{GL}_{r+1}(K_v)\)
  that pulls back the pushout extension along `determinantEmbedding`,
  \(g \mapsto \operatorname{diag}(g, \det g^{-1})\), normalized on the level by the coboundary of
  the coefficient coordinate of `s v`, times \(H_v(\det g, \det h)^{c+1}\). Here
  `H_v = WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v` is the Hilbert pairing in the
  convention of Kazhdan and Patterson. The factors are assembled into a restricted product with
  respect to the lifts of the levels at the tame places.
- The instances `[∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]` and
  `[∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]` give each local extension a group
  topology. `hOpen` requires the lifted level `(D₀).liftedLevel v` to be open for all but finitely
  many `v`, and `hπ` requires each projection onto \(\mathrm{GL}_{r+1}(K_v)\) to be a local
  homeomorphism. These data define the restricted product topology `(D₀).adelicTopology`, used for
  the Whittaker coefficients.
- `ε : μ_n(K) →* ℂˣ` is a character, injective by `hε`. The forms in `W` are genuine for `ε`.
- `σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension` is a homomorphism. The premise `hσ`
  requires `σ γ` to lie over the diagonal image of `γ` in \(\mathrm{GL}_{r+1}(\mathbb{A}_K)\).
- `ω : kpPowerCenterPreimage D₀ c →* ℂˣ` is an arbitrary multiplicative homomorphism, with no
  continuity or genuineness condition. Its domain `kpPowerCenterPreimage D₀ c` is the inverse
  image, under the projection of the cover onto \(\mathrm{GL}_{r+1}(\mathbb{A}_K)\), of the
  diagonal subgroup `kpPowerCenterImage K (r + 1) n c`. This subgroup consists of the diagonal
  matrices with coordinates \((\delta t_i^n)_i\) for ideles \(t_i\) and a scalar idele \(\delta\)
  with \(\delta^{r + 2(r+1)c}\) an `n`-th power (`torusScalarPowerSubgroup c n (r + 1)`). The
  inverse image is the subgroup \(\tilde H_{n,\mathbb{A}}\tilde Z_{\mathbb{A}}\) of the cover on
  which Kazhdan and Patterson define \(\omega\) (§II.1, p. 107). The projection maps it onto the
  diagonal subgroup.

### Local data at a finite place `v`

- `K_v` is the completion `(HeightOneSpectrum.adicAbv K v).Completion`, with the instances of a
  nonarchimedean local field made local. `ι_v = kpFinitePlaceCoefficientEquiv hζ v` is the
  isomorphism \(\mu_n(K) \simeq \mu_n(K_v)\) induced by the completion embedding.
- `σ_v = WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ` is the cocycle
  `steinbergKPCocycle` on \(\mathrm{GL}_{r+1}(K_v)\) with coefficients \(\mu_n(K_v)\). It is built
  from `ρ (.inl v)` carried to \(\mu_n(K_v)\), the Hilbert pairing at `v` and the same `c`. When
  `ρ (.inl v)` satisfies the defect condition of `hcoeff`, `σ_v` is the local cover of Kazhdan
  and Patterson. The property does not assume this.
- `e_v = WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs` is the isomorphism from
  the extension of the factor `(D₀).localCocycle (.inl v)` to the extension of `σ_v`. It lies over
  the identity of \(\mathrm{GL}_{r+1}(K_v)\) and is `ι_v` on the coefficients.
- `j_v = WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs` is `e_v⁻¹` followed
  by the inclusion of the factor at `v` into the adelic extension. The local cover acts on
  functions on the adelic extension by right translation through `j_v`.
- `ε_v = kpFinitePlaceCoefficientCharacter hζ v ε hε` is the faithful character `ε ∘ ι_v⁻¹` of
  \(\mu_n(K_v)\).

### Realizations of \(V_0(\omega_v)\)

A *realization of \(V_0(\omega_v)\)* consists of the following data, the quantifiers of
`KPFinitePlaceWhittakerRankSatisfies`.

- `Dv : LocalSplitData (projection σ_v)`: a splitting of the projection over an open subgroup of
  \(\mathrm{GL}_{r+1}(K_v)\), whose image is preserved locally by each conjugation. It supplies the
  topology `Dv.topology` of the local cover, and `e_v` is required to be a homeomorphism for this
  topology and the given topology of the factor at `v`.
- `P : KPPrincipalSeriesCharacter σ_v Dv ε_v`: a maximal abelian subgroup of the covered torus
  `leviPreimage (BlockShape.singletons (r + 1)) σ_v` with a continuous character that restricts to
  `ε_v` on the coefficients. `P.centralCharacter` is its restriction to the centre of the covered
  torus. `P` must satisfy the following condition. For every `z` in that centre with
  `j_v z ∈ kpPowerCenterPreimage D₀ c`, `P.centralCharacter z = ω (j_v z)`. This expresses that
  `P` extends the local component \(\omega_v\) of `ω`.
- `g`: an element of the local cover over the permutation matrix of the longest permutation
  `Fin.revPerm` (premise `hg`).
- `μ`: a Haar measure on the lifted radical intersection `kpIntertwiningSubgroup σ_v Dv _ g`,
  with its Borel structure `kpIntertwiningBorel`.
- `I : KPPrincipalSeriesIntertwiner _ P (P.weylTwist hg)`: an intertwining map from the principal
  series of `P` to that of its Weyl conjugate, given by the standard intertwining integral for `μ`,
  absolutely convergent at every input and point (`HasKPIntertwiningIntegral`).

The representation \(V_0(\omega_v)\) of this realization is the image of `I`,
`(kpPrincipalSeriesIntertwinerImage _ I).obj.representation`, a genuine smooth representation of
the local cover.

The condition on `P` applies only at the central `z` whose image `j_v z` lies in the domain of
`ω`. For arbitrary kernel homomorphisms `ρ` this membership can fail. The page of
`KPThetaFiniteComponentStatement` gives an example for \(\mathrm{GL}_2\) with `n = 2`, trivial
`ρ` and `c = -1`. There a lift of \(\operatorname{diag}(\pi_v, 1)\) is central in the local covered
torus, but its image lies outside the domain of `ω`. At such `z` the condition does not constrain
`P`. The same page explains why, under `hcoeff`, the image of the centre is expected to lie in the
domain of `ω`. The Library proves this inclusion for a different local model, and the property
keeps the condition.

## The definitions

- `KPThetaLocalWhittakerProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ`: for every
  `ω : kpPowerCenterPreimage D₀ c →* ℂˣ` and every space `W` of smooth metaplectic forms
  (`IsKPSmoothMetaplecticForm D₀ σ ε φ` for every `φ ∈ W`), if
  1. for every continuous character `ψ : AddChar (Adeles K) Circle` that is trivial on `K` and
     nontrivial, some `φ ∈ W` has a Whittaker coefficient `borelWhittakerCoefficient` (along the
     lifts `kpNumberFieldUnipotentLiftFamily` of the unipotent radicals) that is not identically
     zero, and
  2. `v` is a finite place such that `W` is isotypic of type the image of `I` for every
     realization of \(V_0(\omega_v)\) (`IsRightTranslationIsotypic`, for the right translations
     through `j_v`): the linear maps from the image of `I` into `W` that intertwine the local
     action with right translation through `j_v` include a nonzero one, and their images span
     `W`,

  then `KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (0 < ·)`: every
  realization of \(V_0(\omega_v)\) has a space of `ψ_v`-Whittaker functionals
  (`kpWhittakerFunctionals`) of positive complex rank, for every continuous nontrivial
  circle-valued additive character `ψ_v : UnitaryAdditiveCharacter K_v`.
- `KPThetaLocalWhittakerStatement`: for every `K`, `n`, `hζ`, `r`, `c`, `hc`, `ρ`, `J`, `hJ`,
  `s`, `hs`, every choice of topologies with `hOpen` and `hπ`, and every injective `ε`, under the
  two premises
  - `hcoeff`: for every place `v`, every root `α` of type \(A_{r+1}\) and all
    \(a, b \in K_v^\times\), `ρ v (typeASteinbergDefect α a b)` is the inverse of
    `WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b`, so that `ρ v` sends each torus defect
    to the inverse of the Hilbert pairing of Kazhdan and Patterson, and
  - `hTor`: the projection `typeATorusQuotientProjection (r + 1) K`, from the quotient of the
    Steinberg group over `K` by its torus defects to \(\mathrm{SL}_{r+2}(K)\), is injective,

  the cover satisfies `KPThetaLocalWhittakerProperties` with the lift
  `σ = WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor` of the
  rational points and its projection identity
  `WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift`. The construction of this lift
  uses both premises. By `hcoeff` the local torus defects take the inverse values of the Hilbert
  pairing, whose product over all places is trivial on rational pairs
  (`kpNumberFieldPlacePairing_product`). The injectivity `hTor` supplies the descent from the
  Steinberg group over `K` to \(\mathrm{SL}_{r+2}(K)\).

## The hypothesis on `W`

The elements of `W` are smooth genuine automorphic forms for the projection to
\(\mathrm{GL}_{r+1}(\mathbb{A}_K)\), the character `ε` and the lift `σ` of the rational points
(`IsKPSmoothMetaplecticForm`, from `Langlands.Covering.KazhdanPatterson.KPMetaplecticForms`). In
particular they are continuous, genuine and left invariant under `σ` of the rational points, like
the elements of the space \(V_\theta\) on which Kazhdan and Patterson define the global Whittaker
functional (§II.2, p. 118). This hypothesis gives the condition on the coefficients its
intended meaning. `borelWhittakerCoefficient` integrates over matrices with entries in
\(\mathbb{A}_K/K\) and evaluates the function at the lift of a chosen adelic representative
(`matrixLift`). Left invariance under `σ` of the rational points gives, in particular, invariance
under the lifts of the rational upper unipotent matrices. Since `ψ` is trivial on `K`, the
integrand then does not depend on the representative and descends to the quotient. The iterated
averages are the Whittaker coefficient
\(\int_{N(K)\backslash N(\mathbb{A}_K)} \varphi(\tilde n g)\,
\overline{\psi(n_{1,2} + n_{2,3} + \dots + n_{r,r+1})}\,dn\) of p. 118, where \(N\) is the upper
triangular unipotent subgroup of \(\mathrm{GL}_{r+1}\) and \(\tilde n\) is the lift of \(n\). The
hypothesis is sufficient for this descent, not necessary. For a general continuous function the
averages can depend on the chosen representatives and need not transform under the unipotent
radical at `v` by \(\psi_v\).

## Mathematical origin

In the proof of Corollary II.2.6, D. A. Kazhdan and S. J. Patterson (*Metaplectic forms*,
Publ. Math. IHÉS 59 (1984), §II.2, p. 127) pass from part (a) of Theorem II.2.5 (a Whittaker
coefficient of the residues \(\theta\) that is not identically zero) to a nonzero Whittaker
functional on the local component \(V_0(\omega_v)\). On p. 127 the corollary is stated as an
immediate consequence of Theorem II.2.5 and Theorem I.3.5, and the passage from the global
coefficient to a local functional is left implicit. It rests on two facts from p. 118. The global
Whittaker functional on the space \(V_\theta\) of residues integrates over
\(N(K)\backslash N(\mathbb{A}_K)\) against the conjugate of \(\psi\) applied to the sum
\(n_{1,2} + \dots + n_{r,r+1}\) of the first superdiagonal entries. By Theorem II.2.1, \(V_\theta\)
is a restricted tensor product whose factor at `v` is \(V_0(\omega_v)\). The proposition isolates
the local step, for a space `W` that plays the role of \(V_\theta\). Mathematically:

- If the coefficient of \(\varphi\) does not vanish at \(h\), translate \(\varphi\) by the
  component of \(h\) at \(v\). Evaluation of the coefficient at the remaining part of \(h\) is
  then a nonzero linear functional on `W`. It transforms under the unipotent radical at `v` by the
  component \(\psi_v\) of \(\psi\), because the covers at different places commute and the
  splitting of the unipotent radical over \(K_v\) is unique.
- Composed with an intertwining map from \(V_0(\omega_v)\) to `W` that it does not kill, this
  functional gives a nonzero \(\psi_v\)-Whittaker functional on \(V_0(\omega_v)\). Isotypy
  provides such a map.
- The nontrivial characters of \(K_v\) form one orbit under \(K_v^\times\). Conjugation by a lift
  of a diagonal element carries Whittaker functionals for one character to those for another. So
  the conclusion holds for every nontrivial \(\psi_v\).

This module does not carry out this argument.
