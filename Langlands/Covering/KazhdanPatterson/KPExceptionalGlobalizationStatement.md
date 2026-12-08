# Exceptional quasicharacters with a prescribed local component

The module `Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationStatement` defines the
property `Langlands.KazhdanPatterson.KPExceptionalGlobalizationProperties` and states the
proposition `Langlands.KazhdanPatterson.KPExceptionalGlobalizationStatement`. The module states
the proposition and does not prove it.

## Setting

The setting is that of `Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentStatement`.
`K` is a number field, `n` a positive integer with `hζ : (primitiveRoots n K).Nonempty`,
`r : ℕ` and `c : ℤ`. The adelic cover is
`D₀ = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` of
\(\mathrm{GL}_{r}(\mathbb{A}_K)\) by \(\mu_n(K)\), built from the Hilbert symbol of Kazhdan and
Patterson. Its local extensions carry topologies making them topological groups. `σ` lifts the
rational points, and `ε : μ_n(K) →* ℂˣ` is injective. At a finite place `v` the local cover is
`σ_v = WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ`. It is identified with the factor
at `v` of `D₀` by `WeilHilbertSymbol.kpFinitePlaceCoverEquiv`, and its extension maps into the
adelic extension by `j_v = WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`. Its coefficient
character is `kpFinitePlaceCoefficientCharacter hζ v ε hε`, that is, `ε` composed with the
identification of \(\mu_n(K_v)\) with \(\mu_n(K)\).

## The definitions

- `KPExceptionalGlobalizationProperties hζ c hc ρ hJ s hs σ ε hε`: for every finite place `v`,
  every `Dv : LocalSplitData (projection σ_v)` whose topology makes
  `WeilHilbertSymbol.kpFinitePlaceCoverEquiv` a homeomorphism, every inducing datum
  `P : KPPrincipalSeriesCharacter σ_v Dv (kpFinitePlaceCoefficientCharacter hζ v ε hε)` and every
  proof `hσv` of the diagonal formula such that the central character of `P` is exceptional
  (`IsKPExceptionalCharacter σ_v (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c _ hσv`,
  §I.2, p. 71): for every positive simple root \(\alpha\) and every \(a \in K_v^\times\),
  \(\chi_P(\mathbf{s}_v(\alpha^\vee(a)^n)) = |a|_v\), where \(\chi_P\) is the central character
  of `P`, \(\mathbf{s}_v(g) = (1, g)\) the canonical section of the cocycle extension `σ_v` and
  \(|\cdot|_v\) the residue-normalized absolute value of \(K_v\), there are
  `ω : kpPowerCenterPreimage D₀ c →* ℂˣ` and `l : Fin r → ℝ` with
  - `IsKPEisensteinCharacter D₀ c σ ε ω` (a quasicharacter of Kazhdan and Patterson extending
    `ε`, trivial on the lifted rational elements);
  - `IsKPEisensteinExponent D₀ c ω l` (real exponent `l`);
  - `IsKPAdelicExceptionalCharacter D₀ c ω` (exceptional, §II.1, p. 113): for every positive
    simple root \(\alpha = (i, i+1)\), every idele \(x\), every lift \(m\) of \(\alpha^\vee(x)\)
    and every lift \(m'\) of the diagonal matrix with \(-1\) in position \(i\),
    \(\omega(m^n [m, m']^{n(n-1)/2}) = \|x\|\), the idele norm;
  - `P.centralCharacter z = ω (j_v z)` for every `z` in the centre of the covered torus of `σ_v`
    with `j_v z ∈ kpPowerCenterPreimage D₀ c`. Under `hcoeff` this guard holds for every central
    `z`. The radical of the Hilbert pairing at `v` consists of the `n`-th powers
    (`kpNumberFieldPlacePairing_radical_inl`), so the centre of the covered torus projects into
    the scalar-power tuples `torusScalarPowerSubgroup c n r`. The inclusion `j_v` carries these
    into `kpPowerCenterPreimage D₀ c` (compare `kpNumberFieldLocalCenterToAdelic`).
- `KPExceptionalGlobalizationStatement`: for every such number field cover whose kernel
  homomorphisms send the torus defects to the inverse place pairings (`hcoeff`), with `hTor`,
  topologies with the lifted levels open at almost all places and the projections local
  homeomorphisms, and for every injective `ε`, the cover satisfies
  `KPExceptionalGlobalizationProperties` with `σ` the rational lift
  `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor`.

## Mathematical origin

D. A. Kazhdan and S. J. Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.2,
p. 127) state Corollary II.2.6 as an immediate consequence of Theorems II.2.5 and I.3.5.
Theorem II.2.5 concerns the representation attached to a global exceptional quasicharacter
\(\omega\). Theorem II.2.1 (p. 118) identifies its local components with the local exceptional
representations \(V_0(\omega_v)\). To apply this to a given local exceptional representation at
\(v\), the deduction needs a global exceptional quasicharacter whose component at \(v\) is the
given one. The source leaves the existence of such an \(\omega\) implicit. The proposition
isolates it as a globalization input.

The exceptional condition does not determine \(\omega\). It prescribes \(\omega\) only on the
corrected \(n\)-th powers of lifts of the positive simple coroots, by the idele norm, as in the
local condition at \(v\), where the prescribed value is the residue-normalized absolute value.
Kazhdan and Patterson note at the top of p. 114 that one may still twist by a character of the
determinant. For example, multiplying \(\omega\) by \(\|\det\|^s\) with \(s\) real preserves the
three conditions on \(\omega\) and changes the exponent `l` by a common scalar. A construction of
\(\omega\) therefore has to choose the free part compatibly with the prescribed values at \(v\),
the root values, the character `ε` and the triviality on the lifted rational diagonal elements.
This module does not prove the proposition.
