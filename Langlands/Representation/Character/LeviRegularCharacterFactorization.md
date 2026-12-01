# Character values of irreducible representations of block Levi subgroups of `GL_n`

Module `Langlands.Representation.Character.LeviRegularCharacterFactorization`, namespace
`Langlands.Character`.

## Statement

`LeviRegularCharacterFactorizationStatement` (universes `u` for the field and `uV` for the
representation space) says the following. Let `F` be a nonarchimedean local field of
characteristic zero (a field with `ValuativeRel`, a topology, `IsNonarchimedeanLocalField F` and
`CharZero F`), let `n > 0` and let `B : GeneralLinear.BlockShape n` be a block shape of `n`,
with blocks of sizes `n_1, …, n_r` (`B.size i`, `r = B.length`). The block Levi group
`B.Levi F` is the product `∏_i GL_{n_i}(F)`, with the product topology of the topologies of the
groups `GL_{n_i}(F)` coming from `F`. Let `ρ` be a complex representation of `B.Levi F` on a space
`V : Type uV` that is admissible (`IsAdmissible ρ`) and irreducible (`ρ.IsIrreducible`). Then
there are smooth representations `σ_i : SmoothRep ℂ (GL_{n_i}(F))` with spaces in `Type uV`, each
admissible and irreducible, such that for every `m = (m_1, …, m_r) ∈ B.Levi F` whose blocks
`m_i` are all regular semisimple (`IsRegularSemisimple (m i)`: the characteristic polynomial of
`m_i` is separable), there are complex numbers `c_1, …, c_r` with

- `σ_i` has the character value `c_i` at `m_i` for every `i`, and
- `ρ` has the character value `∏_i c_i` at `m`.

Here `HasCharacterValue ρ hρ g c` is the Library's local character value
(`Langlands.JacquetLanglands.HasCharacterValue`): for the Borel σ-algebra and every Haar measure
`μ`, the distribution character of `ρ` agrees with `c · μ` on the test functions supported in some
open neighbourhood of `g`.

The theorem `leviRegularCharacterFactorization` proves the statement.

The statement does not claim that the `σ_i` are unique, and it does not assert that `ρ` is
isomorphic to their external tensor product, although the proof constructs the `σ_i` that way.

## Source and role

In the proof of Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive p-adic
group* (1991), §3, Proposition 4, printed pp. 107–108, the character of a representation of
`GL_n` is compared with the characters of the irreducible constituents of a Jacquet module, which
are representations of a Levi subgroup `M`. For `GL_n` and a block Levi subgroup
`M = ∏_i GL_{n_i}`, this module evaluates such characters block by block, at elements whose
blocks are regular semisimple, for an arbitrary irreducible admissible representation of `M`
over a field of characteristic zero. The result is derived content: it combines the tensor factorization
of irreducible admissible representations of a product (Flath, *Decomposition of representations
into tensor products* (1979), Theorem 1 (1.2); Bernstein–Zelevinsky, *Induced representations of
reductive p-adic groups I* (1977), §§2.1–2.2), Harish-Chandra's theorem that the character of an
irreducible admissible representation of `GL_m(F)` is given near a regular semisimple element by a
constant times Haar measure, and the product formula for the character of an external tensor
product.

## Proof

All three ingredients are Library theorems.

1. The field `F` is realized as a p-adic field by `Langlands.CharZeroLocalField.padicField F`,
   with topological data `Langlands.CharZeroLocalField.topologicalData F`; the carrier of this
   p-adic field is `F` and its topology is the topology of `F`, so the groups and representations
   below are the same in both frameworks. The theorem
   `Langlands.CuspidalSupport.padicLeviAdmissibleFactorization` gives irreducible admissible
   smooth representations `σ_i` of the blocks `GL_{n_i}(F)` (spaces in `Type uV`) and an
   equivalence `e` between `ρ` and the block tensor `B.blockTensor (σ_i)` on `⨂_i V_i`.
2. For each `i`, `Langlands.BaseChange.ordinaryRegularSemisimpleCharacterValues_charZero` gives a
   character value `c_i` of `σ_i` at the regular semisimple element `m_i`.
3. `Langlands.BaseChange.hasTwistedCharacterValue_external`, applied with all twisting
   endomorphisms equal to the identity, gives the twisted character value `∏_i c_i` of the
   external tensor product at `m` for the identity twist; `PiTensorProduct.map_one` and
   `Langlands.BaseChange.hasTwistedCharacterValue_one_iff` turn the identity-twisted values into
   ordinary character values, in both directions. The block tensor `B.blockTensor` is by
   definition this external tensor product.
4. `Langlands.JacquetLanglands.hasCharacterValue_iff_of_equivariant`, applied to the linear
   equivalence underlying `e` and its intertwining property, transports the value `∏_i c_i` from
   the block tensor to `ρ`.

The proof introduces local instances for the Hausdorff, locally compact, totally disconnected
and second countable topologies of the groups `GL_{n_i}(F)`, from
`Langlands.LocalFieldTopology`, which the external tensor product formula requires.
