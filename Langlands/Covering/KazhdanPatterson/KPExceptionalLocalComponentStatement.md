# Local components of exceptional quasicharacters are exceptional

The module `Langlands.Covering.KazhdanPatterson.KPExceptionalLocalComponentStatement` states the
proposition `Langlands.KazhdanPatterson.KPExceptionalLocalComponentStatement`. The module states
the proposition and does not prove it.

## Setting

`K` is a number field, `n` a positive integer with `hζ : (primitiveRoots n K).Nonempty` (a
primitive `n`-th root of unity in `K`), `r : ℕ`, and `c : ℤ` is the parameter of the determinant
twist of Kazhdan and Patterson. For a place `w` (`KTheory.NumberFieldPlace K`) let
\(K_w\) = `placeCompletion K w`. The data of the adelic cover are:

- `hc w`: the kernel of the projection `typeASteinbergProjection r K_w` of the Steinberg group of
  type \(A_r\) onto \(\mathrm{SL}_{r+1}(K_w)\) is central;
- `ρ w`: a homomorphism from that kernel to \(\mu_n(K)\) = `rootsOfUnity n K`;
- `J w`: a subgroup of \(\mathrm{SL}_{r+1}(K_w)\), equal by `hJ` to the integral points
  `integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings w)`, that is
  \(\mathrm{SL}_{r+1}(\mathcal{O}_w)\), at the places of `kpNumberFieldTamePlaces n`, the finite
  places `w` with \(|n|_w = 1\);
- `s w`: a homomorphism from `J w` to the extension of the pushout cover
  `steinbergPushoutCocycle (hc w) (ρ w)` that is a section of its projection over `J w`:
  `(s w x).right = x` (`hs`).

From these data `D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` is the
adelic cover of \(\mathrm{GL}_{r}(\mathbb{A}_K)\) by \(\mu_n(K)\) built from the Hilbert symbol
of Kazhdan and Patterson. The unnamed hypothesis of the proposition (called `hcoeff` elsewhere in
the Library) says that every `ρ w` sends every torus defect `typeASteinbergDefect α a b` to the
inverse of `WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b`.

For a finite place `v`, the local cover at `v` is
`σ_v = WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ`, with the pairing
\(H_v\) = `WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v`. The inclusion of its extension
into the adelic extension is `j_v = WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`. Write
\(\mathbf{s}_v(g) = (1, g)\) for the canonical set-theoretic section of the cocycle extension
`σ_v`, to distinguish it from the level splittings `s w`.

## The statement

Let `ω : kpPowerCenterPreimage D c →* ℂˣ` be a group homomorphism satisfying the algebraic
exceptional condition `IsKPAdelicExceptionalCharacter D c ω`. For every simple root
\(\alpha = (i, i+1)\), every idele \(x\), every lift \(m\) of the diagonal matrix
\(\alpha^\vee(x)\) (with \(x\) in position \(i\) and \(x^{-1}\) in position \(i+1\)) and every
lift \(m'\) of the diagonal matrix with \(-1\) in position \(i\):
\[
  \omega\bigl(m^n [m, m']^{n(n-1)/2}\bigr) = \|x\|,
\]
the idele norm. No continuity or automorphy of `ω` is assumed. Let `v` be a finite place and `χ`
a homomorphism from the centre of the covered diagonal torus
`leviPreimage (BlockShape.singletons r) σ_v` to `ℂˣ` with `χ z = ω (j_v z)` for every `z` whose
image `j_v z` lies in `kpPowerCenterPreimage D c`.

The conclusion holds for every proof `hσv` of the diagonal formula
\[
  \sigma_v(\operatorname{diag} t, \operatorname{diag} u) = \texttt{torusPairing}\ H_v\ c\ t\ u
  \qquad (t, u \in (K_v^\times)^r).
\]
It is `IsKPExceptionalCharacter σ_v H_v c _ hσv χ`: for every positive simple root
\(\alpha = (i, i+1)\) and every \(a \in K_v^\times\),
\[
  \chi\bigl(\mathbf{s}_v(\alpha^\vee(a)^n)\bigr) = |a|_v,
\]
where \(|\cdot|_v\) is the residue-normalized absolute value of \(K_v\)
(`kpAbsoluteValueCharacter`). The left side is the local root character
`kpRootPowerCharacter … χ i (i + 1)`, computed with the section `kpTorusPowerSection` on
diagonal `n`-th powers.

## Mathematical origin

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984)) define the local
exceptional characters in §I.2 (p. 71) by the equality of the root characters with the absolute
value at the positive simple roots. They define the global exceptional quasicharacters in §II.1
(p. 113) by the equality with the idele norm at the positive simple roots. In the setup of
Theorem II.2.1 (§II.2, p. 118) they write an exceptional adelic \(\omega\) through its local
components \(\omega_v\), which give the local exceptional representations \(V_0(\omega_v)\).
Corollary II.2.6 (p. 127) is stated as an immediate consequence of Theorems II.2.5 and I.3.5.
Its deduction uses, implicitly, that the local components of a global exceptional quasicharacter
are exceptional. The proposition isolates this restriction step.

Mathematically, fix a positive simple root \(\alpha\) and \(a \in K_v^\times\). Let \(x\) be the
idele with component \(a\) at `v` and \(1\) elsewhere. By the diagonal formula, the local
corrected power \(u^n [u, b]^{n(n-1)/2}\), for lifts \(u\) of \(\alpha^\vee(a)\) and \(b\) of the
diagonal sign, equals \(\mathbf{s}_v(\alpha^\vee(a)^n)\). Under `j_v` it becomes the corrected
power in the global condition for \(x\): commutators in a central extension depend only on the
projections, and the first factor is trivial away from `v`. Its projection has `n`-th power
entries, so it lies in `kpPowerCenterPreimage D c` and the hypothesis on `χ` applies. Finally the
idele norm of \(x\) is the residue-normalized absolute value \(|a|_v\). This module does not carry
out this argument.
