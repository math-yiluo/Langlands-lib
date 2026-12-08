# Harish-Chandra's regularity theorem on the multiplier-one Harris group

The file states `Langlands.RealReductive.Bridge.HarrisMultiplierOneRegularCharacterStatement`
and does not prove it. It is Harish-Chandra's regularity theorem for the character of an
irreducible unitary representation, specialized to the irreducible summands of the
restriction of a Harris real representation to the multiplier-one subgroup `H = ker ν` of
the real points `G` of a Harris similitude group.

## The statement

Fix a central character `χ`, a Haar measure `μ` on the norm-one group `G₁`, a real
representation `P` (`RealRepresentation`) that is unitary on `G₁`
(`RealRepresentation.IsUnitaryOnNormOne`) with central character `χ⁻¹`, and an irreducible
`(𝔤, K)`-submodule `S` of its compact-finite vectors. The group `H` acts on the Hilbert
closure `harrisSummandClosure P S` of `S` by `harrisSummandAction`; the module
`Langlands.Shimura.PEL.HarrisPacketSummandRestriction` proves this action continuous
(`isContinuousRepresentation_harrisSummandAction`), unitary
(`inner_harrisSummandAction`) and topologically irreducible
(`isTopologicallyIrreducible_harrisSummandAction`).

The conclusion is a function `Ψ : H → ℂ` with `IsMultiplierOneRegularCharacter`: `Ψ` is
continuous on the regular semisimple elements of `H`, and for every test function `f`
(`TestFunction σ χ`) vanishing on the elements of `G₁` outside `H`, the function
`g ↦ f(g) Ψ(g)` is integrable for the Haar measure `μ.comap` on `H`, and its integral is the
trace of the integrated operator `∫_H f(g) R₀(g) dg` in the sense of
`ClozelRealPlace.HasTrace`.

The statement asks for unitarity on `G₁` only, not for a discrete series: the regularity
theorem holds for every irreducible unitary representation. The statement
`HarrisMultiplierOneDiscreteSeriesCharacterStatement` uses it with the unitarity that comes
with a discrete series.

## Relation to Harish-Chandra's theorem

The group `H` is a product of unitary groups `∏_τ U(p_τ, q_τ)`, a connected linear
reductive group, and it is open in `G₁`. A test function vanishing outside `H` restricts to
a smooth function of compact support on `H`: its support in `G₁` is compact and lies in the
open subgroup `H`. The equivariance of a test function under positive real scalars imposes
no condition on its restriction to `H`, since a positive real scalar other than `1` moves
every element of `H` out of `H`.

Knapp, *Representation theory of semisimple groups* (1986), Theorem 10.2 (pp. 333–334)
shows that for an irreducible unitary representation `π` of a linear connected reductive
group the operators `π(f)`, `f` smooth of compact support, are of trace class and
`f ↦ tr π(f)` is a distribution, invariant under conjugation; by Proposition 10.24
(p. 355) the centre of `U(𝔤^ℂ)` acts on it by the infinitesimal character, so it is an
invariant eigendistribution. Theorem 10.36 (p. 372) states Harish-Chandra's theorem that every invariant
eigendistribution is given on the whole group by a locally integrable function whose
restriction to the regular set is real analytic. Harish-Chandra proved it in "Invariant
eigendistributions on a semisimple Lie group", Trans. Amer. Math. Soc. 119 (1965),
457–508. Applied to `π = harrisSummandAction` this function is the `Ψ` of the statement:
local integrability makes `f Ψ` integrable for every compactly supported `f`, and
analyticity on the regular set gives continuity there.

The general form of this theorem in the Library is
`Langlands.Archimedean.HarishChandraRegularCharacterStatement` (module
`Langlands.Representation.Archimedean.HarishChandraRegularCharacter`), for an irreducible
unitary Hilbert representation of a group of the Harish-Chandra class. The present
statement is phrased with the Library's Harris objects (the summand action, Harris test
functions and `IsMultiplierOneRegularCharacter`).
