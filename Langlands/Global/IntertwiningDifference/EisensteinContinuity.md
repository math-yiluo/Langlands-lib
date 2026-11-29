# Continuity of Eisenstein series and linearity of compact constant terms

Throughout, `G` is an affine group scheme over a number field `F`.

- `continuous_out_mul`: let `A` be a subgroup functor of `G` and `f` a continuous complex function
  on `G(𝔸)` with `f(z x) = f(x)` for `z` in the rational subgroup `G(F)`. For every `g`, the
  function `x ↦ f(x̃ g)` on the rational quotient `A(F) \ A(𝔸)`, where `x̃` is the chosen
  representative of the class `x`, is continuous.
- `subgroupConstantTerm_finset_sum`: let `G` be locally of finite type, `H` affine and `j : H → G` a
  closed immersion whose rational quotient `H(F) \ H(𝔸)` is compact. Let `S` be a finite set of
  indices, `c_v` complex coefficients and `f_v`, `v ∈ S`, continuous functions that are left
  invariant under `G(F)`. Then
  `subgroupConstantTerm F j (∑_{v ∈ S} c_v f_v) g = ∑_{v ∈ S} c_v subgroupConstantTerm F j f_v g`.
- `exists_continuous_eisensteinSeries`: let `G` be affine over `F`, locally of finite type and
  connected reductive, `p : P → G` a closed immersion with `P` affine, and
  `r : ParabolicRootPresentation p l a` a root presentation of `P` with Levi `l : M → P` and split
  component `a : A → M`, where the torus embedding `r.data.i` and the map `r.data.f` are
  monomorphisms, the relative Weyl group of `r.data.i` is finite, and `A` and `r.data.T` are split
  tori. Let `iU : U → P` be a geometric unipotent radical, `K` a maximal compact subgroup of `G(𝔸)`
  with Iwasawa coverage for `P` (`IsIwasawaCompact p K`: `K` is compact and `P(𝔸) K = G(𝔸)`),
  `rho` a matrix representation of `G` that is a closed subgroup,
  and `φ` an automorphic function on `U(𝔸)M(F) \ G(𝔸)` in the sense of `IsAutomorphicFunctionOn`
  for the infinite part of `K` and `rho`. Then there is a real `R` such that
  `hK.eisensteinSeries φ λ` is a continuous function on `G(𝔸)` for every parameter `λ` with
  `r.IsRegularParameter hA hT R λ`.

The first two are used to compare constant terms of Eisenstein series for two compacts (module
`CompactChange`), and the third supplies the continuity they need.

## Convention on automorphy

In this page, "`φ` is automorphic on `U(𝔸)M(F) \ G(𝔸)` for the infinite part of `K`" abbreviates
`IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F p iU l)
(K.comap (ofInfinite F G).toMonoidHom) rho φ`. Here `hsmooth : SmoothOfRelativeDimension d G.X.hom`
and `hcalc : AdelicDifferentialCommutator F G hsmooth` are the data that definition takes, and they
are explicit arguments of the statements below, as is the matrix representation
`rho : MatrixRepresentation G (Fin N)`.

## Proof

For `continuous_out_mul`, the function `y ↦ f(y g)` on `A(𝔸)` is continuous and constant on the
classes of the rational quotient, by the invariance of `f`; it therefore descends to a continuous
function on the quotient (`continuous_quot_lift`), and by `apply_out_mk_mul` the descended function
is `x ↦ f(x̃ g)`.

For `subgroupConstantTerm_finset_sum`, the normalized measure on the rational quotient is a
probability measure (`normalizedRationalQuotientHaarMeasure_isProbabilityMeasure`). Each
integrand `x ↦ f_v(x̃ g)` is continuous by `continuous_out_mul`, hence integrable on the compact
quotient, and the integral of a finite sum of integrable functions is the sum of the integrals.

For `exists_continuous_eisensteinSeries`, the Library theorem `eisensteinAbsoluteConvergence`
gives a threshold `R` such that, for every compact set `C` of `G(𝔸)` and every compact set of
`R`-regular parameters in a linear coordinate system, the Eisenstein terms are bounded on `C` by
one summable function on `P(F) \ G(F)`. Fix an `R`-regular `λ` and a point `g₀`. Since `G(𝔸)` is
locally compact, `g₀` has a compact neighbourhood `C`; a coordinate system exists by
`exists_complexParameterEquiv`, and the bound is applied to the one-point set `{λ}`. Each term
`g ↦ φ_λ(γ g)` is continuous (`IsIwasawaCompact.continuous_parameterTwist`, with the continuity of
`φ` contained in `IsAutomorphicFunctionOn`), so the series is continuous on `C` by
`continuousOn_tsum`, and hence at `g₀`.
