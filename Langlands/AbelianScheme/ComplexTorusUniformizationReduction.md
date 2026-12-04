# Polarized complex tori as abelian schemes, from Riemann's theorem and GAGA

Module `Langlands.AbelianScheme.ComplexTorusUniformizationReduction`, namespace
`Langlands.AbelianScheme`.

## Main declaration

`complexTorusUniformization_of_varietyStatement hV hG` is the implication

```text
ComplexTorusVarietyStatement →
  ProperHolomorphicMapAlgebraicityStatement →
    ComplexTorusUniformizationStatement
```

The first hypothesis (module `Langlands.AbelianScheme.ComplexTorusVarietyStatement`)
says that a complex torus `ℂ^d / Λ` with an integral Riemann form is uniformized,
as a complex manifold, by a smooth proper scheme `X` of relative dimension `d`
over `Spec ℂ`. The second (module
`Langlands.AlgebraicGeometry.PointManifold.ProperHolomorphicMapStatement`) says
that holomorphic maps between the complex points of smooth proper complex
schemes come from morphisms of schemes. The conclusion is the proposition of
`Langlands.AbelianScheme.ComplexTorusUniformizationStatement`. The module
proves the implication. It proves none of the three propositions.

## Auxiliary declarations

Complex points carry the topology `rationalSchemeTopology` (a local instance),
and a scheme smooth of relative dimension `n` carries the analytic atlas
`smoothSchemePointCharts`.

- `hom_ext_of_smooth hZ h`: two morphisms `f g : Z ⟶ Y` over `Spec ℂ`, with `Z`
  smooth of some relative dimension and `Y` separated, are equal if
  `z ≫ f = z ≫ g` for every complex point `z` of `Z`. The scheme `Z` is reduced
  (`isReduced_of_smooth_over_field`), so `GroupScheme.hom_ext_rationalPoints`
  applies.
- `smoothOfRelativeDimension_unit`: the monoidal unit of `Over (Spec ℂ)`, the
  base itself, is smooth of relative dimension `0`.

In the namespace `ComplexTorusUniformization`, let `X` be smooth of relative
dimension `d` and `u : ComplexTorusUniformization X hX Λ`. Write `u` for
`u.toFun`.

- `preimage u p` is a chosen `x` with `u x = p`; `toFun_preimage` records this.
- `negPoint u p = u (-preimage u p)`. `negPoint_toFun` gives
  `negPoint u (u x) = u (-x)`, using `u.eq_iff` and that `Λ` is closed under
  negation.
- `addPoint u q = u (preimage (q ≫ fst) + preimage (q ≫ snd))` for a complex
  point `q` of `X ⊗ X = X ×_ℂ X`. `addPoint_eq` gives `addPoint u q = u (x + y)`
  whenever `u x = q ≫ fst` and `u y = q ≫ snd`, using that `Λ` is closed under
  addition.
- `contMDiff_negPoint`: `negPoint u` is analytic. Near `u x₀` it agrees with
  `p ↦ u (-(L p))`, where `L` is the local inverse of `u` at `x₀`
  (`localInverse_eventuallyEq_right`); this composite is analytic by
  `contMDiffAt_localInverse`.
- `contMDiff_addPoint`: `addPoint u` is analytic for the atlas of `X ⊗ X`, which
  is smooth of relative dimension `d + d` (`smoothOfRelativeDimension_tensor`).
  Near `q₀` it agrees with `q ↦ u (L₁ (q ≫ fst) + L₂ (q ≫ snd))` for local
  inverses `L₁`, `L₂` of `u`. The projections are analytic on points by
  `contMDiff_rationalSchemePointsMap`.
- `exists_addHom hG` and `exists_negHom hG` (for proper `X`): GAGA gives
  `m : X ⊗ X ⟶ X` with `lift (u x) (u y) ≫ m = u (x + y)` and `i : X ⟶ X` with
  `u x ≫ i = u (-x)`. The product `X ⊗ X` is proper over `Spec ℂ` as the
  composite of a base change of `X.hom` with `X.hom`.
- `exists_eq_lift`: every complex point of `X ⊗ X` is `lift (u x) (u y)`.
- `unitPoint_comp`: the only complex point of the base is the identity, so
  `f ≫ w = w` for such a point `f`.
- `grpObj u m hm i hi`: the group object structure on `X` in `Over (Spec ℂ)`
  (Mathlib's `GrpObj`) with unit `u 0`, multiplication `m` and inverse `i`.
  Each axiom is an equality of morphisms out of a smooth scheme (`X`, `X ⊗ X`,
  `(X ⊗ X) ⊗ X`, or a product with the unit). By `hom_ext_of_smooth` it is checked
  on complex points. Each such point is written through `u`, so the
  axiom reduces to the corresponding identity in `ℂ^d`.
- `isCommMonObj`: the multiplication is commutative, by the same argument and
  commutativity of addition in `ℂ^d`.
- `connectedSpace u`: the underlying topological space of `X` is connected.
  For an open `W` of `X`, the set of `x` with `u x` landing in `W` is open in
  `ℂ^d`. This uses continuity of `u` and `eventually_mem_open`. If `W` is
  nonempty, then the open subscheme `W` has a complex point
  (`GroupScheme.nonempty_rationalPoints`), so this set is nonempty. A clopen set
  `s` of `X` therefore gives a clopen set of `ℂ^d`, which is empty or everything.
  In the first case `s` is empty. In the second, the complement of `s` is empty.
- `toAbelianScheme u m hm i hi`: the abelian scheme over `Spec ℂ` with underlying
  object `X` and the group structure above. Smoothness comes from `hX`, and
  properness is assumed. Geometric connectedness follows from `connectedSpace`
  and `geometricallyConnected_of_connected_isAlgClosed`.
- `pointHom u m hm i hi : (Fin d → ℂ) →+ ComplexPoints (toAbelianScheme …)`
  sends `x` to `u x`. It is additive because the product of complex points `p`
  and `q` in the group of points is `lift p q ≫ m`. `pointHom_apply` records the
  underlying map.

## Proof of the main theorem

Let `d`, `Λ` and a Riemann form be given. `hV` gives `X`, `hX`, properness and
`u`. `hG` gives `m` (`exists_addHom`) and `i` (`exists_negHom`). The abelian
scheme is `toAbelianScheme u m hm i hi`, and `ψ` is `pointHom u m hm i hi`. Then:

1. `ψ` is continuous: `complexPointTopology` is `rationalSchemeTopology` of the
   underlying scheme, and `u` is analytic, hence continuous.
2. `ψ` is surjective because `u` is.
3. `ψ x = 0` iff `u x = u 0` iff `x - 0 ∈ Λ` (`u.eq_iff`).
4. Analyticity: given `x`, an open `U` and a section `a` over `U` with `u x` in
   `U`, the function `p ↦ complexLocalValue A p U a` agrees, at points of `U`,
   with stalk evaluation of `a`. It is therefore analytic at `u x`
   (`contMDiffAt_of_pointEval`). Its composite with `u` is analytic at `x` as a
   map `ℂ^d → ℂ`, and `contMDiffAt_iff_contDiffAt` turns this into
   `AnalyticAt ℂ`.

## Provenance (derived)

The argument follows the remark after Theorem 6.7 in J. S. Milne,
*Introduction to Shimura Varieties*, in J. Arthur, D. Ellwood and R. Kottwitz
(eds.), *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay
Mathematics Proceedings 4 (2005), printed p. 319 (PDF p. 331); literature ID
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`. There,
by Chow's theorem (Theorem 3.11, printed p. 291), a polarizable complex torus is
a projective algebraic variety and holomorphic maps of polarizable complex tori
are regular. The two hypotheses separate these two uses of Chow's theorem: one
for the variety, one for the group law. The module supplies the rest: the group
axioms, commutativity and connectedness, and the analytic properties of `ψ`.
Milne applies Chow's theorem to holomorphic maps of tori. Here it is applied to
the addition map `X ×_ℂ X → X` and the negation map `X → X` of smooth proper
schemes, which is the form of `ProperHolomorphicMapAlgebraicityStatement`.
