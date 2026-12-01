# Automorphy of isobaric sums of cuspidal representations at the finite places: proof

`Langlands.Global.cuspidalIsobaricRealization` (module
`Langlands.Global.Factors.CuspidalIsobaricRealizationProof`) proves
`Langlands.Global.CuspidalIsobaricRealizationStatement.{u, uQ}`, Getz–Hahn (2024),
Theorem 10.7.5, at the finite places. Take a number field `F` with compact adele
quotient, cuspidal realizations `T i` of `GL_(m i + 1)` with `∑ i, (m i + 1) = r + 1`,
and spectral presentations `P i` whose finite local components are irreducible and
admissible. There is one irreducible automorphic operator subquotient `Q` of
`GL_(r+1)` such that at every finite place `v` some irreducible admissible
representation `A` of `GL_(r+1)(F_v)` is the isobaric sum of the local components,
is a subquotient of their normalized block induction in the given block order, and
embeds into the restriction of `Q` to `GL_(r+1)(F_v)`. Both universe parameters are
kept and all hypotheses are retained.
[Statement](CuspidalIsobaricRealizationStatement.md)

## Proof

The proof is the term

```lean
cuspidalIsobaricRealizationReduction cuspidalInducedConstituentAutomorphy
```

with the universe parameters `u` and `uQ` of the target. It combines two theorems
of the Library.

- `Langlands.Global.cuspidalIsobaricRealizationReduction`
  (`CuspidalIsobaricRealizationReduction.lean`) proves
  `CuspidalIsobaricRealizationReductionStatement.{u, uQ}`: the implication from
  `CuspidalInducedConstituentAutomorphyStatement.{u, uQ}` to the target. Its proof
  takes from `cuspidalIsobaricFiniteFamily` a family `A v` of local isobaric sums,
  one for each finite place, and a finite set `S` of places. Each `A v` is a
  subquotient of the normalized block induction of the local components and, for
  `v ∉ S`, has a nonzero vector fixed by `sphericalSubgroup`. The premise, applied to
  this family, gives `Q` and the injective intertwiners from each `A v` into
  `Q.subquotient.localRepresentation v`.
  [Reduction](CuspidalIsobaricRealizationReduction.md),
  [finite family](CuspidalIsobaricFiniteFamily.md)
- `Langlands.Global.cuspidalInducedConstituentAutomorphy`
  (`CuspidalInducedConstituentAutomorphyProof.lean`) proves
  `CuspidalInducedConstituentAutomorphyStatement.{u, uQ}`. For a family of
  subquotients of the normalized block inductions at the finite places that are
  spherical outside a finite set, it gives one irreducible automorphic operator
  subquotient `Q` into whose local restrictions all members of the family embed.
  The proof uses the restricted tensor product of the local subquotients and the
  meromorphic continuation of Eisenstein series.
  [Constituent automorphy](CuspidalInducedConstituentAutomorphyProof.md)

Applying the reduction to the proved premise gives the target. The module adds no
other declaration.

## Provenance

The proof follows Getz–Hahn's proof of Theorem 10.7.5. At every place the local
isobaric sum is an irreducible subquotient of the local induced representation
(Theorem 10.6.4). It is unramified at all but finitely many places (Theorem 10.6.3).
Langlands' theorem on the irreducible subquotients of the global induced
representation (Theorem 10.7.1 and the discussion after it) then makes the
restricted tensor product of these local constituents automorphic. In the Library,
the local steps at the finite places are `cuspidalIsobaricFiniteFamily`. The global
step at the finite places is `cuspidalInducedConstituentAutomorphy`. The
reduction joins the two. The pages of these modules give the detailed sources of
each step: Tadić (1986), Proposition A.4(ii), for the local subquotient property,
and Langlands (1979), Lemma 1 and Proposition 2, with Bernstein–Lapid (2024), for
the global step.

| Registered source | PDF SHA-256 | Locators |
|---|---|---|
| `getz-hahn-2024-automorphic-representations` | `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507` | Theorem 10.6.3, printed p. 285 (PDF p. 297); Theorem 10.6.4 and Theorem 10.7.1, p. 286 (PDF p. 298), with the discussion after Theorem 10.7.1, pp. 286–287 (PDF pp. 298–299); Theorem 10.7.5 and its proof, p. 288 (PDF p. 300) |

The module was checked in the Library's Lean environment with no errors and no
warnings. The theorem has universe parameters `u` and `uQ` and depends on the axioms
`propext`, `Classical.choice` and `Quot.sound`.
