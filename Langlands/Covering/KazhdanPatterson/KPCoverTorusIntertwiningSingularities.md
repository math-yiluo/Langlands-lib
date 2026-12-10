# Level-uniform singularities of torus intertwining operators on the Kazhdan–Patterson cover

The module `Langlands.Covering.KazhdanPatterson.KPCoverTorusIntertwiningSingularities` states
one proposition, `Langlands.KazhdanPatterson.KPCoverTorusIntertwiningSingularitiesStatement`.
It is the property `Langlands.Covering.CentralCover.CoverTorusIntertwiningSingularitiesFor` of
the module `Langlands.Covering.CentralCoverTorusIntertwiningSingularities`, read at the adelic
Kazhdan–Patterson cover of `GL_r` over a number field, of every degree `n ≥ 1`. The module does
not prove it.

## The covering datum

The data are those of `KPCoverEisensteinInstanceStatement` (module
`Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance`), whose page describes them. In
short: `K` is a number field and `n` a positive integer with a primitive `n`-th root of unity in
`K` (`hζ`), `r` is a natural number and `c` an integer. The cover is the extension
`D.cocycle.Extension` of `GL_r(𝔸_K)` by `μ_n(K) = rootsOfUnity n K`, for the cocycle datum
`D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`, built from the Hilbert
symbol of Kazhdan and Patterson with determinant twist parameter `c`. The premises `hc`, `hJ`,
`hs`, `hcoeff`, `hTor` are those under which the module
`Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationStatement` defines the cover and its
splitting of `GL_r(K)`. The local extensions are topological groups, the lifted levels are open
at almost all places (`hOpen`) and the local projections are local homeomorphisms (`hπ`).

The statement reads `CoverTorusIntertwiningSingularitiesFor F G E π σ` with:

- `F = K` and `G = kpLinearScheme K r`, the general linear group scheme;
- `E = D.cocycle.Extension` with the topology `D.adelicTopology`. It is a topological group by
  `RestrictedProductCocycleData.adelic_isTopologicalGroup`, which uses `hOpen`. The group `E`
  lies in the universe of `K`;
- `π = kpCoverProjection D`, the projection of the cover followed by the inverse of
  `GeneralLinearGroupPoints.adelicEquiv`;
- `σ = kpCoverRationalLift D (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs
  hcoeff hTor)`, the lift of the rational points of the scheme given by the Kazhdan–Patterson
  splitting of `GL_r(K)`.

The property itself contains neither `IsFiniteCentralCovering π` nor `IsRationalLift π σ`.
Under the premises of the statement the Library proves both:
`isFiniteCentralCovering_kpCoverProjection` (module
`Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering`, from `hOpen`, `hπ` and the
finiteness of `μ_n(K)`), and `isRationalLift_kpCoverRationalLift` together with
`WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift`.

The genuine character `ε : μ_n(K) → ℂˣ` and the Haar measure of `KPCoverEisensteinInstanceStatement`
are not data here. The inducing characters `χ` of the property satisfy
`IsCoverTorusInducingCharacter`, which asks `χ` to be injective on the kernel of `π`. So every
such `χ` is genuine for its own faithful character of `μ_n(K)`, and the statement covers all of
them. The intertwining operators are the Library's `intertwiningOperator`. Its integral
`intertwiningIntegral` is taken for the measure `intertwiningMeasure`
(`Langlands.Global.AdelicIntertwiningOperator`): the quotient measure on
`(V(K) ∩ wU(𝔸)w⁻¹) \ V(𝔸)` induced by the Haar measure of the adelic points `V(𝔸)` of the
unipotent radical, normalized so that `V(K) \ V(𝔸)` has volume one. So the normalization of
the measures is fixed by the definitions and is not a datum of the statement.

For `n = 1` the group `μ_1(K)` is trivial and `kpCoverProjection D` is injective. Then the cover
is a cover of `GL_r(𝔸_K)` of degree one, and the statement concerns the principal series of
`GL_r` itself.

## The statement

For every such datum, `KPCoverTorusIntertwiningSingularitiesStatement` asserts the following. For
every parabolic presentation with split torus Levi, unipotent lift, Iwasawa maximal compact
subgroup, closed matrix embedding with archimedean calculus data, and every inducing character
`χ`, there are finitely many roots `β` of the torus in the unipotent radical, with nonzero root
functionals, and sets `Z β ⊆ ℂ` whose closures have empty interior, with the following property.
The intertwining operators `M(w, λ)φ` of all compact-finite sections `φ` for `χ`, of every
finite level and every Weyl conjugation `w`, continue holomorphically, with values smooth
sections, to one domain: the parameters off the hyperplanes `B(λ, β) = c` with `c` in the closure
of `Z β`. The page of `Langlands.Covering.CentralCoverTorusIntertwiningSingularities` gives the
property in full.

Mathematically, the parabolic subgroups of `GL_r` with torus Levi are the Borel subgroups, and
their Levi subgroups are maximal split tori.

## Mathematical origin

Kazhdan and Patterson, *Metaplectic forms*, §II.1, treat the Borel Eisenstein series of their
covers of `GL_r` and sections of varying finite level. For a root `α` they set
`ω_α^n = ω ∘ H_α^n`, and `T_α = {ω : ω_α^n = ‖·‖_𝔸}` (p.110 and p.111).

- On p.110 the global intertwining operator `I_w^*` of the constant term is written, on
  factorizable sections, as the global ratio `∏_{α>0, wα<0} L(ω_α^n) L(‖·‖_𝔸 ω_α^n)^{-1}` times
  the tensor product over the places of local intertwining operators normalized by the local
  factors `L_v(‖·‖_𝔸 ω_α^n) L_v(ω_α^n)^{-1}`. At almost all places the unnormalized local
  operator acts on the normalized invariant vector by the product of the inverse ratios of these
  local factors (Proposition I.2.4, p.63), so the normalized one sends it to the normalized
  invariant vector.
- On p.111 they note that in the open positive chamber the only singularities of `I_w^*` lie on
  the `T_α`, and Theorem II.1.3 gives the analyticity of the `L`-multiplied Eisenstein series on
  the closed positive chamber minus the `T_α`.

These hyperplanes depend on neither the section nor its level. The statement asks for more: one
domain for the whole parameter space, for the Library's operators.

In the models of Kazhdan and Patterson, the factorization of p.110 bounds the possible
singularities on the whole parameter space. Take a factorizable section that is unramified
outside a finite set `S` of places containing the archimedean ones. Here `L(·)` is the complete
`L`-function, the product of the local factors `L_v` over all places (p.110), with the local
factors of p.62 at the finite places and the Gamma factors of p.101 at the archimedean places.

- The global ratio contributes possible poles at the poles of `L(ω_α^n)` and at the zeros of
  `L(‖·‖_𝔸 ω_α^n)`.
- At each place `v`, the local intertwining operator multiplied by the inverses of the unshifted
  local factors is holomorphic in the parameter: Proposition I.2.3 (b) (p.63) at the finite
  places, where the product is a polynomial in the variables `X_α^{±1}`, and Proposition I.6.1
  (p.102) at the archimedean places. The normalized local operator in the bracket of p.110 is
  this holomorphic operator times the shifted factors `L_v(‖·‖_𝔸 ω_α^n)`. So its possible
  poles are the poles of these shifted factors, at the finite places of `S` and at the
  archimedean places. At a place outside `S` it maps the normalized invariant vector to the
  normalized invariant vector of the target space (Proposition I.2.4, p.63) and contributes no
  singularity.

These are possible locations: zeros of the global ratio can cancel poles of the local
operators. The archimedean factors do contribute poles outside the positive chamber. For
`GL_2` over `ℚ` with `n = 1`, trivial inducing data, normalized spherical vectors at all
finite places and the vector of `SO(2)`-weight four at the real place, write `ω_α = ‖·‖_𝔸^s`.
After the substitution `x = cot θ` in the real integral of §I.6, the unnormalized real operator
evaluated at the identity is `∫₀^π sin^{s−1}θ e^{4iθ} dθ`; for weight zero it is
`A(s) = ∫₀^π sin^{s−1}θ dθ = L_ℝ(s) / L_ℝ(s + 1)`. From `cos 4θ = 1 − 8 sin²θ + 8 sin⁴θ` and
`A(s + 2) / A(s) = s / (s + 1)`, the normalized real operator acts on the weight-four vector by a
nonzero constant times `(s − 1)(s − 3) / ((s + 1)(s + 3))`. The global ratio
`Λ(s) / Λ(s + 1)` of completed zeta functions is finite and nonzero at `s = −3`, so the
operator of p.110 has a pole at `s = −3`. That point is a pole of the shifted real factor
`L_ℝ(s + 1) = π^{−(s+1)/2} Γ((s + 1)/2)`.

For a fixed inducing character, the archimedean factors, and hence their poles, do not depend
on the level. At a finite place, by contrast, the possible poles of a root `α` form a vertical
progression. At a place `v ∈ S` where `ω_α^n` is unramified, the factor
`L_v(‖·‖_𝔸 ω_α^n) = (1 − ω_α^n(ϖ_v) q_v^{-1})^{-1}` is, in the coordinate `s = ⟨λ, α^∨⟩`, a
function of `q_v^{-ns}`. Its poles form an arithmetic progression of step `2πi / (n log q_v)` on
a vertical line that does not depend on `v`. As the level grows, `S` grows, and the union of
these progressions over all places can be dense in that line. This is why the property asks
only that the closures of the sets `Z β` have empty interior, not that the singular hyperplanes
form a locally finite family.

This bound is a calculation in the source models. Transferring it to the Library's
`intertwiningOperator`, with its sections, parameters and measure, is a separate step that this
file does not carry out; the next paragraph lists the differences.

Kazhdan and Patterson do not state the result in this form. Their quasicharacters `ω`, their
induced models and their normalizations of the operators differ from the Library's pairs
`(χ, λ)`, its sections and its `intertwiningOperator`, which applies the intertwining integral to
the twisted section and multiplies by a height factor.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142
  (source `kazhdan-patterson-1984-metaplectic-forms`, PDF page = printed page − 33):
  the local `L`-factors at the finite places, p.62; Propositions I.2.3 (b) and I.2.4, p.63;
  the archimedean intertwining integrals and Gamma factors of §I.6, p.101, and
  Proposition I.6.1, p.102; §II.1, pp.107–111, in particular the expression for `I_w^*` on
  p.110, and Theorem II.1.3 with the paragraph before it on p.111.
