# Local matching through a fixed isomorphism of centralizers

Let `F` be a topological field, `D` a division ring with a ring topology, and let `GL_n(F)` and
`Dˣ` carry Borel σ-algebras. For measures `μ` on `GL_n(F)`, `μ'` on `Dˣ`, functions `f`, `f'`
and elements `γ ∈ GL_n(F)`, `γ' ∈ Dˣ`, the proposition `MatchAt μ μ' f f' γ γ'` says that the
orbital integrals of `f` at `γ` and of `f'` at `γ'` agree for all compatible quotient measures
built from Haar measures on the two centralizers that are associated: one is the image of the
other under some isomorphism of topological groups sending `γ` to `γ'`.

`MatchAt.orbitalMatchingVia` proves: if `MatchAt μ μ' f f' γ γ'` holds and
`Ψ : glCentralizer γ ≃ₜ* divisionCentralizer γ'` is an isomorphism of topological groups with
`Ψ γ = γ'`, then `OrbitalMatchingVia γ γ' Ψ μ μ' f f'`: the orbital integrals agree whenever
the measure on the centralizer of `γ'` is the image under `Ψ` of the measure on the
centralizer of `γ`.

Proof. Given a right invariant Haar measure `μC` on the centralizer of `γ`, its image under
`Ψ` is a Haar measure, and the pair is associated by `Ψ` itself; apply the hypothesis.

## Origin

The matching identity is that of Deligne–Kazhdan–Vignéras, *Représentations des algèbres
centrales simples p-adiques*, 1984, §B.2.a (printed p. 83): the orbital integrals of `f` are
those of `f'` extended by zero. For corresponding regular elements the measures on the two
centralizers are transported along the identification of the centralizers induced by the
`F`-algebra isomorphism `F[γ] ≃ F[γ']` with `γ ↦ γ'` (Badulescu, *Correspondance de
Jacquet–Langlands pour les corps locaux de caractéristique non nulle*, 2002, §6, printed
p. 746). The freedom to use any isomorphism of topological groups sending `γ` to `γ'` is not
taken from these sources: it is the Library's definition `IsDivisionAssociatedMeasure`, which
`MatchAt` uses. Its docstring explains when it agrees with the algebraic transport.
