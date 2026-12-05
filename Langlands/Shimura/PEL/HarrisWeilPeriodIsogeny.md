# Rational isogenies from equal classes of Weil-frame periods

`exists_iso_of_classOf_eq` is the converse of `classOf_eq_of_weilFrames`.
It assumes the full faithfulness of the complex torus functor
(`ComplexTorusFullFaithfulnessStatement`, a hypothesis). Take two polarized
complex actions with Riemann forms linked to their polarizations by the
finite Weil–Riemann formula for the same sign `ε` (`hBX`, `hBY`), and
Weil-frame periods of these data. If the periods have the same class at a
level `K`, then there are an equivariant rational isomorphism `e`, a rational
unit `q` with `e^∨ λ_Y e = q λ_X` in rational homomorphisms
(`IsRationalDualPullbackMultiple`), and an element `b ∈ K` with
`ηY(z) = e(ηX(z · ρ(b)))` for every `z`, where `ρ(b)` is the underlying unit
of the similitude `b` in the finite-adelic algebra on which the Tate frames
are defined.

The proof extracts from the equality of classes a rational change of basis
`g`, uses it to compare the regular frames, which then realize the same complex
structure, and applies the rational isogeny `frameIso` of
`ComplexRegularFrameIso`; the polarization multiple comes from
`isRationalDualPullbackMultiple_of_normalizedForms`.

This is the injectivity of the period description of complex points: two level
data with the same image in the double coset space are isogenous compatibly
with all structures (R. E. Kottwitz, *Points on Some Shimura Varieties Over
Finite Fields*, J. AMS 5 (1992), §8).
