# Splitting of Eisenstein constant terms on a dense imaginary domain

`Langlands.Global.EisensteinGenericConstantTermPartsStatement` gives the splitting of
`EisensteinConstantTermPartsStatement` on a common open dense set of imaginary source
parameters. It uses the same group, inducing forms, Eisenstein family, and intertwined
coefficient families.

For each nested summand the pointwise meromorphic relative continuation has a holomorphy
domain `DR`. Its preimage under the imaginary parameter map is open and dense in every
real linear coordinate chart. The summable regular-region formula holds for all presentations
of the nested parabolics. The relative continuation is automorphic at every imaginary point
of `DR`. When the two parabolics coincide, its value at such a point is the parameter twist
of the inducing form.

The proposition supplies one set `good` of real source parameters with open dense preimage
in every linear chart. For each `x ∈ good`, the imaginary parameter `i x` belongs to every
applicable Weyl pullback of a relative holomorphy domain. At `i x ∈ DE ∩ DM`, the continued
Eisenstein family and the two parts along each standard `Q` are automorphic. The main part
is the finite sum of the relative continuations with the intertwined coefficients. The
remainder is the difference of the full constant term and that sum. Along each `R ⊆ Q`
both parts have finite polynomial-orbit expansions, with a uniform degree-plus-one budget,
finite real-part sets in the closed negative cone, and a uniform bound of the form
`‖i x‖ + kb` in a fixed Hermitian norm. The real parts of the remainder exclude zero. Its
labels come from the Bruhat cells whose Weyl element sends a source Levi root outside the
root lattice of `Q`.

## Mathematical origin

Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
Clay Math. Proc. 13 (2011), §6, pp. 321–323. The regular constant-term expansion is Proposition 4.
Formulas (12) and (13) give the main sum and the remainder labels, Lemma 6 gives the sign
assertion, and Corollary 2 gives the uniform bounds. This version uses the same continuation
argument on the common regular domain of the summands. Generic holomorphy for the intrinsic
Eisenstein series gives open dense imaginary domains by the finite Levi slice construction.
The Weyl maps on the full-source parameter spaces are linear isomorphisms, so the finitely
many real pullbacks of those domains have open dense intersection.

[Splitting and bounds](AdelicEisensteinConstantTermPartsStatement.md)
