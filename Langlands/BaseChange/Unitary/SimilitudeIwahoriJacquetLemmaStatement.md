# Jacquet's lemma for the standard Iwahori subgroup of a similitude model

The module `Langlands.BaseChange.Unitary.SimilitudeIwahoriJacquetLemmaStatement` states
Jacquet's lemma for the standard Iwahori subgroup of the similitude group of a similitude
model, along the radical of a positive elementary parameter. The file states the theorem
and does not prove it.

## Statement

`SimilitudeIwahoriJacquetLemmaStatement` (universe levels `u v w x`). Let `S` be a
Hausdorff topological commutative ring (`IsTopologicalRing S`, `T2Space S`) and `n ≠ 0`
(`NeZero n`). Let `C : SimilitudeModel S n` be a similitude model, `π : Sˣ`, and
`p : C.PositiveElementaryParameter π` a positive elementary parameter, with shape
`p.shape`. Write `N = C.standardRadical p.shape` for its block upper unitriangular
radical and `M = C.standardLevi p.shape` for its standard Levi subgroup. Assume:

- `∀ w, ValuativeRel.valuation (C.unitary.B w) (C.scalar (π : S) w) < 1`: the image of `π` in
  every coefficient field `B w` has valuation less than one;
- `ρ : Representation ℂ C.G V` is admissible (`IsAdmissible ρ`);
- `K : Subgroup M` contains a conjugate `(C.leviIwahori p.shape).map (MulAut.conj m)` of the
  standard Iwahori subgroup of the Levi, for some `m : M`;
- the Jacquet module `Jacquet.action ρ N M (C.standardLevi_le_normalizer p.shape)`, the
  unnormalized action of `M` on the `N`-coinvariants of `V`, has a nonzero `K`-fixed vector.

Then `fixedVectors ρ C.iwahori ≠ ⊥`: `ρ` has a nonzero vector fixed by the standard Iwahori
subgroup `C.iwahori`.

`C.iwahori` and `C.leviIwahori` are defined in `SimilitudeIwahori`. `C.iwahori` is the
subgroup of the hyperspecial subgroup `C.K` of elements whose coefficient matrices have all
entries strictly below the diagonal in the maximal ideal, and `C.leviIwahori P` is its
intersection with the standard Levi of shape `P`. `PositiveElementaryParameter` and
`standardRadical` are defined in `SimilitudeElementaryFunctions`, `standardLevi` in
`SimilitudeSatake`, and the lemma `standardLevi_le_normalizer` (`M` normalizes `N`) in
`SimilitudeElementaryTrace`.

## Source

For a reductive group over a nonarchimedean local field with an Iwahori subgroup `B` and a
standard parabolic `P = MN`, Jacquet's lemma says that the canonical projection from the
`B`-fixed vectors of an admissible representation `V` to the `B ∩ M`-fixed vectors of the
Jacquet module `V_N` is surjective:

- D. Renard, *Représentations des groupes réductifs p-adiques*, French version dated
  9 July 2026, Théorème VI.6.1 (lemme de Jacquet, printed p. 176), for an open compact
  subgroup admitting an Iwahori decomposition with respect to `P`;
- W. Casselman, *The unramified principal series of p-adic groups I. The spherical
  function*, Compositio Math. 40 (1980), 387–406, Proposition 2.4 (printed p. 395), for the
  minimal parabolic, where the projection is moreover bijective;
- A. Borel, *Admissible representations of a semi-simple group over a local field with
  vectors fixed under an Iwahori subgroup*, Invent. Math. 35 (1976), 233–259.

The statement draws only the consequence that a nonzero fixed vector of the Jacquet module
gives a nonzero `C.iwahori`-fixed vector of `V`. It allows a subgroup `K` containing a Levi
conjugate of the Iwahori subgroup of `M`, because translating a `K`-fixed vector by an
element of `M` gives a `C.leviIwahori p.shape`-fixed vector. The parabolic is the one
contracted by the positive element `p.t`. The hypothesis on `π` makes `p.t` contract the
radical `N` into the Iwahori subgroup, as in the choice of a strictly dominant element of the
split center of `M` in the sources.
