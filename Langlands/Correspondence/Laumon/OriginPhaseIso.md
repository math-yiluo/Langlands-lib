# The isomorphism part of the finite-origin phase

Module `Langlands.Correspondence.Laumon.OriginPhaseIso`. The theorem
`localFourierOriginPhaseIso_of_inputs` proves `LocalFourierOriginPhaseIso` (module
`OriginPhaseParts`): the map `d` of the finite-origin phase is an isomorphism. The hypotheses
are the following.
- `InfiniteFourierLisseVanishingStatement` and a nontrivial character `ψ`.
- For every input, an exchange `t` satisfying `IsLocalFourierChartExchange`. It is used for the
  constant complex `originConstantComplex ℓ K`.
- The data `h, h₀, V, c, t, θ` of `IsLocalFourierOriginPhase` with
  `IsTraitSpecializationTriangle`, `IsLocalFourierChartExchange` and `IsChartVanishingShift`.

Perversity is not used here; it enters through `V` and `c`.

## The argument

Let `x` be the closed pair in the strict local special fibre, `xs = Lx^*`, `Li^*` the
special-fibre restriction of the local chart and `Ψ` its nearby cycles.

1. `d` is `H^{-1}` of the stalk map induced by `m = CompOfEq ≫ xs(Θ)`, followed by
   isomorphisms. So it suffices that `xs(Θ)` is an isomorphism (`isIso_map_map_map_app_comp`).
2. `Θ = t.hom₃ ≫ T.map(kiso) ≫ θ` with `kiso = localFourierStrictKernelIso bc K q`. Here
   `t.hom₃` and `θ` are isomorphisms by `IsLocalFourierChartExchange` and
   `IsChartVanishingShift`. So it suffices that `xs(T.map kiso)` is an isomorphism
   (`isIso_map_comp₃`).
3. The system `T` is functorial: `T.map kiso` is the third component of a morphism of
   vanishing-cycles triangles over `Li^* kiso` and `Ψ kiso`. Since `xs` is triangulated, it
   suffices that `xs(Li^* kiso)` and `xs(Ψ kiso)` are isomorphisms (`isIso_map_hom₃_of_exists`).
4. For `G ∈ {Li^*, Ψ}`, `isIso_map_map_localFourierStrictKernelIso_origin` and
   `isIso_map_map_originQuotient` reduce this to the vanishing of the triangulated functor
   `xs ∘ G ∘ L(pr)^* ∘ [2] ∘ LFTK ∘ [-1]` on the first vertex `Lb^* Li^* K_T` of the
   specialization triangle.
5. That vertex is the restriction to the origin trait of the constant complex
   `K'' = originConstantComplex ℓ K` (`originConstantRestrictionIso`). By
   `isZero_map_map_of_localFourierStrictKernelIso` it suffices that `xs ∘ G` vanishes on the
   pullback `Z''` of the strict global kernel of `K''` to the local chart.
6. For `G = Li^*`: the exchange `t''` of `K''` has first component the pullback-square
   comparison. So `Li^* Z''` is the pullback of the special-fibre restriction of the global
   kernel, which vanishes (`isZero_infiniteFourierChartKernel_special`), and
   `isZero_obj_of_isIso_map` applies.
7. For `G = Ψ`: apply `xs` to the vanishing-cycles triangle `Li^* Z'' → Ψ Z'' → Φ Z''`, which is
   distinguished. Its first vertex vanishes by step 6. Its third vertex is identified by
   `t''.hom₃` and the comparison `x ≫ (map of special fibres) = x_g` with the stalk at `x_g` of
   the global vanishing cycles of `K''`. That stalk vanishes by
   `isZero_localFourierGlobalStrictPoint_vanishingCycles_upperStar`, since `K''` is lisse on all
   of `A`. So the middle vertex vanishes (`isZero_map_obj₂`).

## Sources

This is the argument of Fu's proof of Lemma 4.1 (L. Fu, *A Thom–Sebastiani theorem in
characteristic p*, Math. Res. Lett. 21 (2014), printed pp. 112–113).
- The specialization triangle `K' → K → j_! RΦ(K)`, whose first term `K'` is a constant complex,
  and its image under the Fourier kernel (steps 3–5) are Fu's.
- So is the cancellation of the vanishing cycles of its first term (steps 6–7). There, the
  vanishing of the special restriction of the kernel (step 6) is the remark that the kernel is
  extended by zero over the point at infinity.
- The cancellation rests on the lisse vanishing at infinity for the constant complex. This is
  Laumon's Théorème (1.3.1.2) (G. Laumon, *Transformation de Fourier, constantes d'équations
  fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987), printed p. 146), in the
  form of his Proposition (2.3.3.1)(i) (printed p. 161). Here it enters as
  `InfiniteFourierLisseVanishingStatement`.

Two shift conventions follow Laumon. The shift `[-1]` of the source (the generic cone is `V[1]`)
and the shift `[2]` of the chart side are those of Lemme (2.4.2.1)(i) (printed p. 162). The
degree `H^{-1}` of the shifted stalk, which is `H^1` of the unshifted one, is that of Laumon's
Définition (2.4.2.3) of `F^(0,∞')` (printed p. 163).

## Instances

The proof provides the shift compatibilities and triangulatedness of `Ψ`, from its definition
`L(ε)^* ⋙ R(j)_* ⋙ L(i)^*`. It also provides those of `L(i)^*`, with its domain written as the
strict chart; the Library term has the domain `(traitNearbyModel …).total`, on which instance
search fails. The instances of `localFourierTraitKernel` are provided inside
`isIso_map_map_originQuotient`.
