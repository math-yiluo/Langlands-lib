# Comparison of the products of local zeta quotients on Ω

`divisionOutsideComponentsZetaComparison` proves
`DivisionOutsideComponentsZetaComparisonStatement`. Let `A` be a central
division algebra of dimension `(r + 1)²` over a number field `E` whose
unit group scheme `G'` is connected reductive, and let `T` and `T₁` be
irreducible summands of `L²([G'])` with the same components outside a
finite set `Ω` of finite places (`IsOutsideComponentsMember`). For any
additive Haar measures `meas w` and `meas₁ w` on `E_w ⊗_E A` at the
places `w ∈ Ω`, there are zeta pairs `(R w, R' w)` of `T` for `meas w`
and `(R₁ w, R₁' w)` of `T₁` for `meas₁ w`, with `R w` and `R₁ w` nonzero,
and a nonzero constant `c` such that for all large real `t`

`∏_{w ∈ Ω} R' w (q_w^(-(1 - t))) / R w (q_w^(-t))
  = c ∏_{w ∈ Ω} R₁' w (q_w^(-(1 - t))) / R₁ w (q_w^(-t))`.

## Lean proof

The theorem is one application of published results.

1. `divisionOutsideComponentsSemilocalZetaComparison_of`, in
   `DivisionZetaSemilocalAssembly`, derives
   `DivisionOutsideComponentsSemilocalZetaComparisonStatement` from three
   premises. They are supplied by
   `DivisionZeta.divisionGlobalZetaFunctionalEquation` (the global zeta
   functional equation `Z(Φ, s, f) = Z(Φ̂, n - s, f̌)` for every summand
   of `L²` of the unit group of a central division algebra),
   `GodementJacquet.SimpleAlgebra.nonsplitAbsolutelyCuspidalZetaData`
   (local zeta data of absolutely cuspidal representations of a nonsplit
   central simple algebra over a `p`-adic field), and
   `GodementJacquet.SimpleAlgebra.idempotentInductionZetaData` (passage of
   those data to representations induced from the maximal parabolic
   subgroup of an idempotent).

   The semilocal comparison gives a finite set `S ⊇ Ω` of finite places,
   common additive characters and Haar measures on `S`, local zeta pairs of
   `T` and `T₁` at every place of `S` with nonzero direct members, and a
   nonzero constant. With these, the products over `S` of the local zeta
   quotients agree up to that constant for large real `t`. The proof of
   `divisionOutsideComponentsSemilocalZetaComparison_of` factors the global
   zeta integrals of product tests and coefficients along `S` and its
   complement. It uses the nonvanishing of a direct global zeta integral
   proved in `DivisionZetaDirectTestNonzero`, and divides the two global
   functional equations.

2. `divisionOutsideComponentsZetaComparisonReduction`, in
   `DivisionOutsideComponentsZetaComparisonReduction`, derives the target
   from the semilocal comparison and two local results, which
   `divisionMemberSphericalZetaQuotient` and
   `divisionMemberZetaCharacterChange` prove. At the places of `S \ Ω` the
   components of `T` and `T₁` are spherical with the same prescribed
   spherical Hecke character. The spherical result gives equal local
   quotients with nonzero dual members, and these cancel from both products
   for large `t`. At `w ∈ Ω`
   the reduction transports each pair to the prescribed character `ψ w` and
   to the measures `meas w` and `meas₁ w`. Changing the additive measure
   multiplies a quotient by a positive scalar. Changing the character
   multiplies it by a nonzero constant times a factor common to `T` and
   `T₁`. These scalars and constants are absorbed into the new
   proportionality constant.

## Sources

The Lemma of P. Deligne, D. Kazhdan and M.-F. Vignéras, *Représentations
des algèbres centrales simples p-adiques* (1984), B.1.e, printed
pp. 80–81, divides the global functional equations of the two
representations. These equations are written with partial `L`-functions
and products of local `ε`-factors, as in R. Godement and H. Jacquet,
*Zeta Functions of Simple Algebras*, LNM 260 (1972), Corollary 13.8,
printed p. 179. The proof here makes a comparison of the same kind with
the global zeta functional equation of Godement–Jacquet, Theorem 13.8,
printed p. 179. It uses product tests and coefficients as in the proof of
Corollary 13.8, printed pp. 180–181. The nonvanishing of the chosen
direct global zeta integral is a derived input, not taken from either
source.
