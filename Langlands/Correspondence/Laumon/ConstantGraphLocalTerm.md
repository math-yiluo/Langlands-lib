# The local term of the graph of a constant endomorphism

Module `Langlands.Correspondence.Laumon.ConstantGraphLocalTerm`, namespace
`Langlands.Henniart.Laumon` (the main results in its subnamespace `ConstantGraph`). It imports
`Langlands.MathlibBase` and weil-conjectures' `WeilConjectures.TraceFormula.ContractingGraphCriterion`
and `WeilConjectures.TraceFormula.Main`, with the same `open` lines and the same two removed
instances (`CategoryTheory.sfbRegularAbMonoidal`,
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`) as the other modules on local terms
of curve automorphisms. [Lean source](ConstantGraphLocalTerm.lean)

## Setting

`ℓ` is a prime, `k` a field of prime characteristic `p ≠ ℓ`, and `X` an object of
`Over (Spec k)` that is locally of finite type, quasi-compact and separated over `k` (the
hypotheses of weil-conjectures' trace classes). A `k`-rational point is a morphism
`x : point k ⟶ X` (weil-conjectures' `RationalPoint X`, with `point k` the object `Spec k` of
`Over (Spec k)` and `toPoint X : X ⟶ point k` the structure morphism). No smoothness, properness
or dimension hypothesis on `X` is used.

## Definitions

- `ConstantGraph.unitGraph ℓ h`: the graph correspondence `Correspondence.ofGraph 𝟙_ h v` of an
  endomorphism `h : X ⟶ X` on the monoidal unit `𝟙_ = ℚ̄_ℓ` of `Dᵇc(X)⟦ℚ̄_ℓ⟧`, with `v` the
  inverse of the monoidal unit isomorphism `𝟙_ ≅ h^* 𝟙_` of `boundedConstructibleUpperStar`.
  This is the correspondence of `CurveAutomorphismGraphPointLocalTermStatement`, for any
  endomorphism.
- `ConstantGraph.const x`: the constant endomorphism `toPoint X ≫ x : X ⟶ point k ⟶ X` through a
  rational point `x`.
- `ConstantGraph.constFixedLocus ℓ x`: a presentation of the fixed locus of
  `unitGraph ℓ (const x)` (weil-conjectures' `Correspondence.FixedLocus`) with fixed scheme
  `point k` and inclusion `x`. A morphism `g : T ⟶ X` equalizes `𝟙` and `const x` exactly when
  `g = toPoint T ≫ x`, so the fork on `x` is an equalizer, with lift `toPoint T` (unique as
  `point k` is terminal).

## Results

- `maximalIdeal_stalk_spec_field_eq_bot`: the local ring of `Spec K`, `K` a field, at its point
  has maximal ideal `0` (the stalk is the localization of `K` at the zero ideal).
- `map_maximalIdeal_stalkMap_comp_spec_field_eq_bot`: for morphisms of schemes
  `f : X ⟶ Spec K` and `g : Spec K ⟶ Y`, the stalk map of `f ≫ g` at any point sends the
  maximal ideal to `0`. It is the composite of the stalk maps of `g` and `f`; the first is a
  local homomorphism into a local ring with maximal ideal `0`.
- `ConstantGraph.comp_const`: `x ≫ const x = x`, so `x` is a fixed point of `const x`.
- `ConstantGraph.map_maximalIdeal_stalkMap_const_le_sq`: the stalk map of `const x` at any point
  sends the maximal ideal `𝔪` into `𝔪²` (indeed to `0`).
- `ConstantGraph.graphStalkMap_unit_const`: the stalk at `x` of the coefficient map of
  `unitGraph ℓ (const x)` (weil-conjectures' `Correspondence.graphStalkMap`) is the identity.
  This is weil-conjectures' unit coherence
  `WeilBoundedConstructible.eqToHom_comp_upperStarComp_hom_app_unit` for the composite
  `x ≫ const x = x`, after cancelling the unit isomorphism `𝟙_ ≅ x^* 𝟙_`.
- **`ConstantGraph.localTerm_traceClass_unitGraph_const_eq_one`**: for every presentation `F` of
  the fixed locus of `unitGraph ℓ (const x)`, every `B` quasi-compact and proper over `k`, and
  every `j : B ⟶ F.F` whose underlying morphism is an open and a closed immersion and whose image
  is the single point of `F.F` over `x` (the point `F.liftPoint x _` of weil-conjectures), the
  local term `((unitGraph ℓ (const x)).traceClass F).localTerm j` is `1`.

## Proof of the main result

By `map_maximalIdeal_stalkMap_const_le_sq` and `comp_const`, weil-conjectures'
`Correspondence.isContractingAt_ofGraph_of_map_maximalIdeal_le_sq` shows that the graph
correspondence of `const x` is contracting at `x`. For a graph correspondence contracting at a
rational fixed point, weil-conjectures'
`Correspondence.localTerm_traceClass_ofGraph_eq_trace_of_isContractingAt` (its form of
Varshavsky's Theorem 2.1.3) identifies the local term along an open and closed part, proper over
`k`, with underlying set that point, with the categorical trace of the stalk map
`graphStalkMap`, an endomorphism of `x^* 𝟙_`. By `graphStalkMap_unit_const` this stalk map is the
identity. The trace of the identity of `x^* 𝟙_` is computed by transporting along the unit
isomorphism `e : x^* 𝟙_ ≅ 𝟙_` (the duality of `x^* 𝟙_` is Mathlib's `exactPairingCongrLeft e`):
weil-conjectures' `categoricalTrace_conj` reduces it to the trace of the identity of the unit
`𝟙_`, which is `1` by weil-conjectures' `categoricalTrace_id_tensorUnit`.

All results depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Mathematical context

For every `X` as in the setting, the scheme-theoretic fixed locus of the constant endomorphism
`const x` is `Spec k`, embedded by `x`: this is the equalizer computation behind
`constFixedLocus`, and it uses no smoothness. Under the same hypotheses the module computes the
local term with `ℚ̄_ℓ` coefficients directly from weil-conjectures' contraction criterion (the
constant map is the extreme case of a contracting correspondence), as the trace of the
coefficient map on the stalk at `x`, here `1`, without cycle classes or purity isomorphisms.

When `X` is moreover smooth and proper over `k`, as is the proper smooth curve `C` to which
`curveAutomorphismGraphPointLocalTermProportionalReduction` applies the result, the value also
follows from SGA 5, Exposé III. That exposé takes torsion coefficients such as `ℤ/ℓⁿ` (III 1.1,
printed p. 76). The Lefschetz–Verdier formula III 4.7 (printed p. 109) is stated under the
hypotheses of III 4.4 (proper morphisms, printed p. 102). In that situation, III 4.12 and
(4.12.1) (printed pp. 111–112) give the local term at an isolated fixed point as the intersection
term `(C'·C'')_z` times the pairing of the fibre maps. The intersection term is the image in the
coefficient ring of the intersection multiplicity when `C'` and `C''` are closed subschemes of
the product of smooth factors (compare III 4.3, printed p. 101). Here `C'` is the graph of
`const x`: the correspondence `X` with legs `c'₁ = const x` and `c'₂ = 𝟙` (the identity leg is
the one III 4.12 asks to be quasi-finite and flat), that is, the closed subscheme `{x} × X` of
`X × X`; and `C''` is the diagonal. At `(x, x)` their tangent spaces `0 ⊕ T_x X` and
`{(v, v)}` are complementary in `T_x X ⊕ T_x X`, so they meet transversally with intersection
multiplicity `1`. The fibre maps
of the identity coefficient maps pair to `1`, so the local term with coefficients `ℤ/ℓⁿ` is `1`
for every `n`. Without smoothness this argument does not apply. For example, for
`X = Spec k[ε]/(ε²)` the fixed locus is still the reduced point, but in
`X × X = Spec k[a, b]/(a², b²)` the graph and the diagonal are cut out by the zero divisors `b`
and `a − b`. The contraction computation of this module covers that case too.

The result serves to fix normalizations: the proportionality statement
`CurveEndomorphismGraphPointLocalTermProportionalStatement` of
`Langlands.Correspondence.Laumon.CurveEndomorphismGraphPointLocalTerm` gives local terms of graph
correspondences on a curve up to a factor independent of the endomorphism, and the constant
endomorphism determines that factor.
