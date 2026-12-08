# The Kazhdan–Patterson realization of Eisenstein sections

The global comparison makes the averaging quotient compact. The quotient is
taken by the part of the factorizable subgroup lying in the subgroup generated
by the rational diagonal torus and the power center. On that part a section
transforms by the starred character `ω'` times the half modulus
(`kpEisensteinSections_mul_of_mem_star`): `ω'` agrees with `ω` on the power
center and is trivial on the rational diagonal elements, where the section is
invariant and the half modulus is `1`. Hence the normalized integrand
`h ↦ ω'(h)⁻¹ δ(h)⁻¹ f(hg)` descends to a continuous function on the compact
quotient. `integrable_kpSectionAverageIntegrand_of_section` therefore makes it
integrable against the given invariant probability measure, for every section
and every point.

The rational extension of the inducing character allows the Eisenstein
section space to be written as induction from the rational diagonal torus
and power-center subgroup together. The product formula makes the half
modulus trivial on the rational diagonal torus. The equivariant torus
isomorphism can then be applied to the normalized slice at each point.
Evaluation at the torus identity recovers the section average. For each fixed
level, `IsKPTorusStoneVonNeumannDatum.exists_finset_of_rightInvariant` supplies
a common finite family of right cosets supporting the target slices.
Evaluation on representatives embeds the fixed-level subspace into a
finite-dimensional function space. This and the inverse isomorphism on
slices give the isomorphism of sections, including its regularity.

The right translation formula is immediate under the integral. The reverse
implication for right invariance uses injectivity of the isomorphism and
closure of the Eisenstein section space under right translation.

For the Weyl identity, the quotient homeomorphism pulls the probability
measure on the conjugate quotient back to an invariant probability measure.
`IsKPTorusStoneVonNeumannDatum.average_eq_average` identifies the torus
averages for the two probabilities, giving equality of the section averages
by evaluating the corresponding torus slices at the identity.
When the real exponent `λ` of `ω` satisfies `λᵢ − λᵢ₊₁ > 1`
(`IsKPEisensteinDominant`), the spherical bound for a KP section gives joint
integrability for the additive Haar measure on `𝔸_K` normalized by
`meas(𝔸_K / K) = 1` (`IsCovolumeOneAdeleHaar`). The change of Weyl
coordinates then identifies the two averages for the transported measures.

At a tame place, `WeilHilbertSymbol.kpLocalTameTorus_decomposition_of_commutes`
writes each covered torus element centralizing the lifted integral torus
as a product of an element of the power center and an integral torus lift.
The scalar-power subgroup lies in the radical because the Hilbert pairing
is skew-symmetric and its values have exponent dividing the degree of the
cover. The local diagonal commutator formula then shows that the power
center commutes with the covered torus, so it belongs to the local
maximal abelian subgroup. When that subgroup
contains the lifted integral torus as well, every covered torus element
outside it fails to commute with some integral torus lift. This gives
the local separation used for the normalized spherical vectors.

The factorization clause then follows from
`exists_kpSectionAverageFactorization`. Outside the finite set, the
hypotheses of the clause make the starred character trivial on the
intersection of the lifted level with the factorizable subgroup, and the
section right invariant under the lifted levels. The average inherits this
right invariance. It is genuine for the injective coefficient character and
satisfies the normalized left law (`IsBorelInducedLaw`)
`Φ f(mg) = ω'(m) δ_B^{1/2}(p(m)) Φ f(g)` for `m` in the factorizable subgroup,
where `p` is the projection to `GL_r(𝔸_K)` and `δ_B^{1/2}` the Borel half
modulus, as on p. 109 of Kazhdan and Patterson. Restricted to a single place,
this multiplier is the local spherical character. Write a local component as a
torus element, a unipotent element and a lifted-level element. The unipotent
and level parts do not change the average. If the torus part `m` lies in the
local inducing subgroup, left translation by the component multiplies the
average by the local multiplier at `m`, which is the value of the local
spherical vector at the component. If the torus part `m` lies
outside the local inducing subgroup, separation gives an integral torus
lift `k` that does not commute with `m`. Their commutator is a nontrivial
coefficient `a`, so its image under the injective coefficient character is
not `1`. Left translation by `k` preserves the average, because `k` lies in
the local inducing subgroup and both factors of the multiplier are `1`
there: `ω'` is trivial on the lifted level by hypothesis, and the half
modulus of an integral torus lift at a tame place is `1`
(`borelHalfModulus_localEmbedding_eq_one`), since its diagonal entries are
units. Right translation by `k` preserves it by level invariance. Comparing
the two translations multiplies the value by the image of `a`, so the
average vanishes at such components, as does the local spherical vector.
The average is therefore the product of the normalized local spherical vectors
outside the finite set and a factor at the finite set. That factor evaluates
the average at the family whose components outside the finite set are the
identity.

The theorem `kpFactorizableSectionsStatement_holds` proves
`KPFactorizableSectionsStatement` for the cover built from the Weil Hilbert
symbol, with the adelic topology on the global cover. The torus input is the
global Stone–von Neumann comparison `kpAdelicStoneVonNeumann`. For each
compatible choice of characters and local maximal abelian family, the
hypotheses of `IsKPTorusStoneVonNeumannDatum` are assembled from the
following facts:

- the rational power-center subgroup is maximal abelian in the covered
  torus (`kpAdelicTorusMaximalAbelian`);
- the factorizable subgroup is maximal abelian in the covered torus;
- the power center is central in the covered torus by the idelic commutator
  formula;
- the coefficient subgroup is finite and central, and it contains all
  commutators;
- the factorizable subgroup is open;
- small neighborhoods of the identity in the covered torus come from the
  restricted-product topology: finite-place open subgroups and archimedean
  power-center neighborhoods (`kpAdelicTorus_small`);
- the supporting cosets are finite in number by the tame centralizer
  decomposition (`kpAdelicTorus_support`).

The local separation at tame places is the one described above.

The comparison follows Kazhdan and Patterson, *Metaplectic forms* (1984),
§II.1, pp. 107–109, and Proposition II.1.2 on p. 110 for the Weyl operator.
