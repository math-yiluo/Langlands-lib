# Cuspidal support for covers of GL from the theory inside covered standard Levis

Module `Langlands.Covering.KazhdanPatterson.CoverCuspidalSupportReduction`,
namespace `Langlands.KazhdanPatterson`.

The theorem `kpCuspidalSupport_of_leviTheory` proves

`KPLeviParabolicGeometryStatement.{u} → KPLeviCuspidalTheoryStatement.{u} →
KPLeviCuspidalJordanHolderStatement.{u} → KPCuspidalSupportStatement.{u}`.

Kaplan–Lapid–Zou, Proposition 5.6 (cuspidal support of genuine
irreducible representations of covers of \(\mathrm{GL}_r\), module
`Langlands.Covering.KazhdanPatterson.KPCuspidalSupportStatement`) follows
from three statements about covered standard Levi subgroups
\(\widetilde M_K\): the parabolic geometry and the basic cuspidal theory
(Bernstein–Zelevinsky 2.3, 2.5, 2.8, 2.9 (iv) ⇒ (i) and (i) ⇒ (ii);
module `Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryStatements`)
and the equality of Jordan–Hölder factors for associated cuspidal data
(Bernstein–Zelevinsky 2.9 (i) ⇒ (iii); module
`Langlands.Covering.KazhdanPatterson.CoverCuspidalJordanHolderStatement`).
The reduction uses part 2 of the geometry statement (the lifted radicals
are limits of compact subgroups) and parts 1, 3 and 4 of the cuspidal-theory
statement, all for `K = Finset.univ`. Bernstein–Zelevinsky's paper is
*Induced representations of reductive p-adic groups. I*, Ann. Sci. ENS
(4) 10 (1977), 441–472, §2, printed pp. 446–450.

## Route of the proof

The premises are stated for the Levi-in-Levi functors
`kpLeviInduction` of `Langlands.Covering.KazhdanPatterson.CoverStandardFamily`
inside \(\widetilde M_{\mathrm{univ}}\), and with the cuspidality
`IsKPStandardCuspidal`, while the conclusion concerns the
closed-semidirect induction `kpNormalizedInduction` to the whole cover,
genuine representations and `IsKPLeviQuasicuspidal`. The module bridges
these formulations.

**The whole cover as a Levi.** `mem_kpStandardLevi_univ` shows that every
element of the cover lies in \(\widetilde M_{\mathrm{univ}}\), because the block
shape with all simple roots has no cuts, so all coordinates lie in one
block. `univSubgroupEquiv` identifies a subgroup containing every element
with the whole group, as a continuous group isomorphism `e`.

**Comparison of the two inductions.** In `closedSemidirectInductionIso`,
for a closed Levi decomposition `T` whose radical `T.U` is unimodular
(`Aubert.General.IsUnimodularModulus`), closed-semidirect normalized
induction with the trivial radical character is isomorphic to the
general normalized induction `Aubert.General.normalizedInductionFunctor`
of `T.isSemidirectDecomposition`. Both are smooth induction from `T.P` of
a representation on the same space. The covariance `u m ↦ δ^{1/2}(m) ρ(m)`
agrees with `p ↦ δ_P^{1/2}(p) ρ(m(p))` because, with `U` unimodular,
`δ_P^{1/2}` is the inflation of the Levi half modulus
(`Aubert.General.closedHalfCharacter_eq_comp_projection`), and the two
Levi projections agree (`triple_projection_eq`). The unimodularity comes
from part 2 of the geometry statement for `K = Finset.univ`, transported
from `Ũ_I ∩ M̃_univ` to `Ũ_I`
(`isLimitOfCompactSubgroups_of_continuousMulEquiv`), through
`Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups`.
`leviInductionUnivIso` then identifies the pullback along `e` of the
general induction to the whole cover with the Levi-in-Levi induction
into \(\widetilde M_{\mathrm{univ}}\), by
`Aubert.General.GroupTransport.inductionIsoApp`.

**Transport along `e`.** The lemmas of namespace
`Langlands.KazhdanPatterson.CuspidalSupportReduction` show that pullback along a continuous group isomorphism
preserves and reflects irreducibility, subrepresentations, subquotients,
nonzero intertwiners and the Jordan–Hölder comparison
`HaveSameJordanHolderFactors`
(`Classification.TwoFactorCommutativity.haveSameJordanHolderFactors_of_comp`),
and transfers these along the isomorphisms above.

**Cuspidality.** `isKPStandardCuspidal_iff` proves that `IsKPStandardCuspidal σ D hn I ρ`
holds exactly when `IsKPLeviQuasicuspidal σ D hn (kpRootShape r I) ρ.representation`
does. A refinement `S` of the shape with roots `I` whose refined
parabolic is proper flattens to the shape of a proper subset `J ⊂ I`
(`exists_ssubset_of_refinedParabolic_ne_top`, by
`Aubert.cuts_subset_flatten` and
`GeneralLinear.BlockShape.length_lt_flatten`), and every `J ⊂ I` arises
in this way (`exists_refinement_of_ssubset`, by
`Aubert.exists_refinement_of_cuts_subset` and
`Aubert.eq_wholeRefinement_of_refinedParabolic_eq_top`). The lifted
radical of such a refinement is `Ũ_J ∩ M̃_I` (`kpLeviRefinedRadical_eq`)
and the normalized Jacquet module along it has the coinvariants of
`Ũ_J ∩ M̃_I` as carrier (`subsingleton_kpLeviJacquet_iff`, by
`Jacquet.Localization.relations_one`).

**Genuineness.** In `genuine_of_injective_induced`, if a nonzero genuine
representation embeds into the induction of an irreducible
representation `ρ` of the Levi, then the coefficients act on `ρ` through
the same character. The vectors on which they act by that character form
a subrepresentation by centrality of the coefficients. It contains the
nonzero value `f(x)` of a nonzero function `f` in the image, because the
coefficients have trivial modulus (`halfModulus_coefficient`) and
`f(ζ x) = f(x ζ)`. Irreducibility makes it the whole representation.

**Existence.** The pullback of an irreducible genuine `π`
embeds into some `i^univ_I ρ` with `(I, ρ)` a cuspidal datum (part 1 of
the cuspidal-theory statement). Thus `π` embeds into the closed-semidirect
induction of `ρ`, and `ρ` is genuine and quasicuspidal for the shape
`kpRootShape r I`. Every block shape is of this form (`exists_kpRootShape_eq`).

**Uniqueness.** Two such embeddings make the pullback of `π` a common
irreducible subquotient, and part 3 gives the association.

**Equivalences.**
`Aubert.General.RepresentedParabolic.association_tfae_of_implications`
assembles association, a nonzero intertwiner, equal Jordan–Hölder
factors and a common irreducible subquotient. Association gives a nonzero
intertwiner (part 4) and equal Jordan–Hölder factors (the Jordan–Hölder
statement), and a common irreducible
subquotient gives association (part 3), each transported along `e`.
The induced representation is nonzero by part 4 applied to `g = 1`.
The resulting list is reordered to that of the conclusion.
