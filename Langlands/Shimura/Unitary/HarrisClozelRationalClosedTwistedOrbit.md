# Closed twisted orbits of rational norm-one points of the Harris division group

`twistedOrbitFunction_integrable_of_isClosed` in `Langlands.TraceFormula.TwistedOrbitHomeomorph` makes the twisted orbit function of a compactly supported continuous test integrable once the twisted orbit is closed. This module proves that closedness for rational norm-one points of the Harris division group, both in the norm-one adelic group and in the full adelic group. The argument is derived. Its first step is the standard compactness argument showing that conjugacy classes of elements of a cocompact discrete subgroup are closed, here in twisted form. The division section takes `D : CentralSimpleUnitaryData E F A n`, whose definition requires `1 < n`.

Notation: `Gd` is the Harris division group, `AG` its adelic points `G(𝔸_F)`, `Nd` the norm-one subgroup, `A₀` the positive split centre `intrinsicSubgroup F (canonicalTorus F Gd)`, `θc` Clozel's involution `divisionAdelicInvolutionContinuous D` on `AG`, and `θd` its restriction `divisionNormOneInvolution D` to `Nd`. `TwistedOrbit θ r` is the set of `twistedConj θ y r = y⁻¹ * r * θ y`.

## A general closedness criterion

`isClosed_twistedOrbit_of_compactQuotient`. Let `G` be a weakly locally compact topological group, and `Γ` a closed subgroup with the discrete topology and compact quotient `LeftQuotient Γ` (the right cosets `Γ y`). Let `θ : G ≃ₜ* G` map `Γ` into itself. Then `TwistedOrbit θ r` is closed for every `r ∈ Γ`.

Proof. The quotient map is open and surjective, so `exists_isCompact_subset_image_of_isOpenMap` (module `Langlands.TraceFormula.TwistedSupportCompact`) gives a compact `L ⊆ G` with `G = Γ L`. Let `S` be the set of points of `Γ` on the orbit. It is closed in `G`: it is the image of a subset of the discrete space `Γ` under the closed embedding of `Γ`. If `y = g c` with `g ∈ Γ` and `c ∈ L`, then `y⁻¹ r θ(y) = c⁻¹ s θ(c)` with `s = g⁻¹ r θ(g) ∈ S`. Conversely `c⁻¹ s θ(c)` lies on the orbit for every `s` on the orbit (`twistedConj_mul`). So the orbit is the projection to `G` of the closed set of pairs `(c, z) ∈ L × G` with `c z θ(c)⁻¹ ∈ S`. The projection is a closed map because `L` is compact (`isClosedMap_snd_of_compactSpace`).

## The Harris division group

- `divisionPositiveCentreInvSqrt hG b`. The logarithmic coordinates `positiveCentreEquiv` followed by `positiveCentreLogEquiv` identify `A₀` with a real vector space. This is the point of `A₀` whose coordinate is `-(1/2)` times the coordinate of `b`. `divisionPositiveCentreInvSqrt_inv_mul_inv` states that its inverse squared is `b`. Hence `exists_inv_mul_inv_eq_divisionPositiveCentre`: every `b ∈ A₀` is `a⁻¹ * a⁻¹` for some `a ∈ A₀`.
- `twistedOrbit_divisionAdelic_eq_image`. For `x : Nd`, `TwistedOrbit θc x` is the image of `Set.univ ×ˢ TwistedOrbit θd x` under `intrinsicNormOneDecomposition F Gd hG : A₀ × Nd ≃ₜ* AG`. By `divisionAdelicInvolution_intrinsicNormOneDecomposition`, `θc` acts on the decomposition as `(a, m) ↦ (a⁻¹, θd m)`. Since `x` is `(1, x)`, twisted conjugation by `(a, m)` sends it to `(a⁻¹ a⁻¹, m⁻¹ x θd(m))`. The previous item shows that the first coordinate runs over all of `A₀`.
- `isClosed_divisionTwistedOrbit_of_normOne`. If `TwistedOrbit θd x` is closed in `Nd`, then `TwistedOrbit θc x` is closed in `AG`. The decomposition is a homeomorphism, and `Set.univ ×ˢ` a closed set is closed.
- `isClosed_divisionNormOneTwistedOrbit`. If `x` lies in `rationalNormOneSubgroup F Gd`, then `TwistedOrbit θd x` is closed. This is the general criterion for `Γ = rationalNormOneSubgroup F Gd` in `Nd`. `Γ` is discrete (`rationalNormOneSubgroup_discreteTopology`), hence closed. The quotient is compact by `divisionAlgebraUnitsCompactQuotient`, which needs `D.IsDivision`. `θd` preserves `Γ` by `divisionNormOneInvolution_mem_rationalNormOneSubgroup_iff`.
- `isClosed_divisionTwistedOrbit_of_rational`. If `x` lies in `rationalNormOneSubgroup F Gd`, then `TwistedOrbit θc x` is closed in `AG`. This combines the two previous items.

All division statements assume `hdiv : D.IsDivision` and `hG : IsConnectedReductive Gd`.

## Scope

This page proves closedness only at rational points. At an adelic point that is not twisted conjugate to a rational point, such as a point of a non-principal class in a regular twisted norm fibre, the compactness argument does not apply. This module does not treat closedness there.
