# The Harish-Chandra homomorphism

Module `Langlands.Representation.CuspidalSupport.HarishChandraHomomorphismProof`, namespace
`Langlands.Aubert.General.RepresentedParabolic`.

`harishChandraHomomorphism` proves `HarishChandraHomomorphismStatement.{u, v}`. For a
nonarchimedean local field `k : Type u`, a connected reductive `G` and an actual rational
parabolic `P = MN`, it gives a
ring homomorphism `φ : z ↦ z_M` from the centre of the category of smooth representations of
`G(k)` to that of `M(k)`, with carriers in `Type (max u v)`. The homomorphism satisfies
`i_P^G(z_M) = z` on every `i_P^G(σ)` and `r_P^G(z) = z_M` on every `r_P^G(π)`, and the centre
for `M(k)` is a finitely generated module over the centre for `G(k)` through `φ`
(`Module.compHom _ φ`). [Statement](HarishChandraHomomorphismStatement.md)

## Proof as implemented

The theorem applies `harishChandraHomomorphismReductionStatement_holds.{u, v}`
to second adjointness, the joint basis at a special maximal compact subgroup and finiteness.
[Reduction](HarishChandraHomomorphismReduction.md)

1. `leviSecondAdjointness.{u, v}` proves `LeviSecondAdjointnessStatement`. Normalized
   induction is left adjoint to normalized Jacquet restriction along the opposite
   parabolic, on carriers in `Type (max u v)` (Renard VI.9.6, (VI.9.6.1)).
   [Second adjointness](../Exponents/LeviSecondAdjointnessProof.md)
2. `BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence.{u}` supplies a special
   maximal compact subgroup `K₀` and a single identity-neighbourhood basis of compact
   open subgroups normal in `K₀`. Each basis member has an Iwahori decomposition for
   every standard parabolic (Renard V.5.1–V.5.2, printed pp. 122–123 / PDF pp. 128–129).
   [Joint basis theorem](../../BruhatTits/SpecialCompact/JointBasisProof.md)
3. `harishChandraFiniteness_of_centerFunctions.{u, v}` proves
   `HarishChandraFinitenessStatement` using `Langlands.CuspidalSupport.bernsteinCenterFunctions.{u, v}`.
   The latter describes the centre by scalars on the induced representations
   `i_{P_a}^G(ρ_a ⊗ ω)` (Renard VI.10.4, Theorem, second sentence, and Remark 1).
   [Finiteness](HarishChandraFiniteness.md) · [Centre description](BernsteinCenterFunctionsProof.md)

The first two inputs give `LeviCenterComponentsLiftStatement`. For every central element
`z` for `G(k)` and every smooth `σ` of `M(k)`, the component of `z` at `i_P^G(σ)` is
`i_P^G(f)` for some endomorphism `f` of `σ` (`Renard.CenterComponentsLift`). Faithfulness
of `i_P^G` makes these lifts into a central element for `M(k)` and gives the ring homomorphism
`leviCenterDescent`. The induction compatibility is `leviCenterDescent_induction`.
The Jacquet compatibility `leviCenterDescent_jacquet` follows through the first adjunction
`r_P^G ⊣ i_P^G`.

The finiteness theorem applies to this homomorphism by its induction compatibility.
It identifies both centres with products of Bernstein component rings. Evaluation on
twisted inductions, using induction in stages, identifies the homomorphism with
restriction of functions along the Levi map on components. The proof bounds both the
fibre sizes and the number of module generators of each Levi component ring over its
ambient component ring uniformly. These bounds give finiteness on the full products.
[Restriction on component rings](BernsteinLeviComponentProduct.md)

The axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French edition dated
9 July 2026, VI.10.5, Proposition, printed p.213 / PDF p.219. The inputs are VI.9.6,
printed p.201 / PDF p.207; VI.10.4, Theorem and Remark 1, printed pp.211–212 / PDF
pp.217–218, and VI.7.3, printed p.185 / PDF p.191. Renard constructs `i*_{MG}` geometrically
from the finite morphism `Ω(M) → Ω(G)`. Here the homomorphism comes from lifting central
components along induction. Its finiteness comes from the same identification of the
centres with functions on the components. The registered source ID is
`renard-2026-representations-groupes-reductifs-padiques`, SHA-256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
