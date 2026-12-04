# Quotient representatives and Hilbert weights

Let `F` be a number field and `A` a finite-dimensional `F`-algebra. Write `G`
for the unit group scheme of `A` in the basis `Module.finBasis F A`, `P` for
its adelic points, `H` for the norm-one subgroup `normOneSubgroup F G` with
Haar measure, `Γ = rationalNormOneSubgroup F G` for the principal lattice in
`H`, and `Q = CanonicalQuotient F G` for the canonical automorphic quotient
with its measure `canonicalMeasure F G`.

## The transversal

A `DivisionDomain` consists of a measurable set `D.set ⊆ H` with compact
closure that is a fundamental domain (`IsFundamentalDomain`) for left
translation by `Γ` and Haar measure. `D.measure` is Haar measure restricted
to `D.set`, a finite measure because the closure is compact.
`rationalLatticeEquiv` identifies the rational group points with `Γ`.

`divisionQuotientMap` sends `x ∈ H` to its class in `Q`. It is measurable
and invariant under left translation by `Γ`. When `G` is connected
reductive, `measurePreserving_divisionQuotientMap` shows that it carries
`D.measure` to `canonicalMeasure F G`. The proof writes the map as the
quotient `H → Γ \ H` followed by `canonicalNormOneQuotientHomeomorph`. It
then uses `normOneRationalQuotientHaarMeasure_eq` for the first map and
`measurePreserving_canonicalNormOneQuotientHomeomorph` for the second.

## Weights of Hilbert vectors

For `u ∈ L²(Q)`, `quotientWeight F A u` is the composite of
`divisionQuotientMap` with a fixed measurable representative of `u` (the
`mk` of its almost-everywhere strongly measurable function). It is
measurable (`measurable_quotientWeight`) and invariant under `Γ`
(`quotientWeight_rational_mul`). When `G` is connected reductive,
measure preservation gives `L²` on `D.set`. Finiteness of `D.measure`
then gives integrability (`integrable_quotientWeight`), and the same holds
for the complex conjugate (`measurable_conjQuotientWeight`,
`integrable_conjQuotientWeight`).

## Coefficients as integrals

`coefficient F A hG u v g` is the inner product `⟨v, R(g) u⟩` of the right
regular representation on `L²(Q)`. The private lemma `coefficient_integral`
writes it as `∫_Q conj(v(q)) · u(q g) dq` by `L2.inner_def` and the
almost-everywhere formula for the right translate
(`coeFn_rationalQuotientL2RightTranslate`). Both vectors are replaced by
their measurable representatives up to null sets, using right invariance
of the quotient measure. `coefficient_inverse_integral` changes variables
by right translation by `g` to obtain
`coefficient F A hG u v g⁻¹ = ∫_Q u(q) · conj(v(q g)) dq`.

## Existence of a transversal

From here on `A` is nontrivial, `G` is connected reductive, and every
nonzero element of `A` is a unit (the hypothesis `hdiv`). Then
`nonempty_divisionDomain` constructs a `DivisionDomain`. The canonical
split component is a maximal split torus
(`FiniteAlgebraUnits.isMaximalSplitTorus_of_isSplitComponent`), and
`AdelicSiegelFactors.centralSplitCompactQuotient` gives a compact set `K`
whose `Γ`-translates cover `H`. Then
`LeftCosetSpace.relativelyCompactFundamentalDomain` supplies a Borel
fundamental domain with compact closure; its proof chooses the domain
inside a relatively compact open neighbourhood of `K`.

## The scalar ray

The scalar point `a_t = divisionRay F A t` lies in the canonical subgroup
(`canonicalSubgroup_division_eq_positiveScalar`), so it acts trivially on
`Q`. It also commutes with every point. Right translation by `a_t h`
therefore sends the class of `x` to the class of `x h`. With measure
preservation of `divisionQuotientMap` this gives, for every `t ∈ ℝ` and
`h ∈ H`:

* `coefficient_split_integral`: `coefficient F A hG u v (a_t h)` is
  `∫_(D.set) conj(w_v(x)) · w_u(x h) dx`;
* `coefficient_inverse_split_integral`: `coefficient F A hG u v (a_t h)⁻¹`
  is `∫_(D.set) w_u(x) · conj(w_v(x h)) dx`,

where `w_u = quotientWeight F A u` and `w_v = quotientWeight F A v`, and
`dx` is `D.measure`.

## Instance path

The module locally removes the instance
`Module.FaithfullyFlat.instOfNontrivialOfFree`. Under `Nontrivial A` that
instance gives a second proof of `Module.Free F A`, and hence a second
elaboration of `FiniteAlgebraUnits.groupScheme (Module.finBasis F A)`. The
two elaborations are definitionally equal, but the group scheme is
reducible, so unifying them unfolds its construction. The removal keeps
the instance path of the definitions this module uses. It does not
affect importing modules.

## Source

The pairing on the canonical quotient follows the pattern of the
inner-product integral in Godement–Jacquet, *Zeta Functions of Simple
Algebras* (1972), equation (13.1), printed p. 176 (PDF p. 186). There the
integral pairs vectors with opposite fixed central characters modulo the
rational points and the full adelic centre; this module pairs arbitrary
vectors of `L²(Q)`, where `Q` is the quotient by the rational points and
the canonical positive centre.
The retained source is `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
`86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568`.
