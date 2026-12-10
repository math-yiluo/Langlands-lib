# The infinitesimal character of normalized induction

`Langlands.RealReductive.InducedInfinitesimalCharacterStatement` states S5.5 for
a linear real reductive group of inner type. The real Cartan subalgebra `𝔥`
is the direct sum of the split component `𝔞` and a θ-stable Cartan subalgebra
`𝔱` of the zero Levi Lie algebra. The direct-sum map is addition in the
common real algebra. The complex Cartans are images under scalar extension
of the inclusions of `𝔱` and `𝔥`. The parameter on `𝔥_ℂ` is determined by
its values `Λ_σ(t) + ν(a)` on `1 ⊗ (a + t)`.

`IsHarishChandraParameter` uses the mirror Verma right ideal of
`Langlands.Algebra.HarishChandra.vermaIdeal`. The weight for this right ideal
is `Λ + ρ_X`, with `ρ_X` the half-sum of roots positive at the real-regular
`X`. The usual left Verma construction with the opposite positive roots has
highest weight `Λ − ρ_{−X} = Λ + ρ_X`. For central elements the two
projections to the Cartan enveloping algebra agree by the weight-zero PBW
decomposition, with negative root vectors ordered first for that left Verma
construction. `HasInfinitesimalCharacterOnHarishChandraModule` uses
`IsHarishChandraModuleOf` to specify the actions on the smooth `K`-finite
vectors and `HasSpecifiedInfinitesimalCharacter` for scalar action by the
resulting algebra character.

The statement gives one algebra character for each `Λ`, and equality of
characters precisely on the absolute complex Weyl orbits. The Weyl group
acts on the full dual, including the central directions, which every root
reflection fixes. For fixed `Λ_σ` and an ambient parameter `Λ`, each Weyl
element determines at most one `ν` by restriction to `𝔞`. The statement
records finiteness of the set of such `ν` and the bound by the Weyl group
order.

Knapp, *Representation Theory of Semisimple Groups* (1986), §VIII.5–6,
printed pp. 218–225, gives the Harish-Chandra parameter and its normalized
induction formula. Lemma 8.17 and (8.24)–(8.25), pp. 219–220, give the
projection and shift, and the Verma construction on p. 221 yields the
character. Proposition 8.20 and (8.33), p. 224, give the two implications
for Weyl orbits. Proposition 8.22, p. 225, uses irreducible unitary inducing
data in its formulation. Its computation (8.34)–(8.36) uses the scalar
enveloping-center action, which is the hypothesis here. The fibre bound is
the consequence of restricting the parameter to the direct summand `𝔞`.
