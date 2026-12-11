# Iwahori-fixed vectors and unramified principal series for similitude groups

The module `Langlands.BaseChange.Unitary.SimilitudeIwahoriPrincipalSeriesStatement` states
the theorem of Borel and Casselman for the similitude group of a similitude model. The file
states the theorem and does not prove it.

## Statement

`SimilitudeIwahoriPrincipalSeriesStatement` (universe levels `u v w x`). Let `S` be a
Hausdorff topological commutative ring and `n ≠ 0`, let `C : SimilitudeModel S n` be a
similitude model, and let `ρ : Representation ℂ C.G V` be a complex representation of its
similitude group. Suppose `ρ` is admissible (`IsAdmissible ρ`), irreducible
(`ρ.IsIrreducible`), and has a nonzero vector fixed by the standard Iwahori subgroup
(`fixedVectors ρ C.iwahori ≠ ⊥`). Then `C.IsUnramifiedPrincipalSeriesSubquotient ρ`: for
some unramified character `χ : C.UnramifiedCharacter` of the diagonal torus, `ρ` is a
subquotient (`Correspondence.IsSubquotientOf`) of the normalized smooth induction
`C.unramifiedPrincipalSeries χ` from the standard Borel subgroup.

`C.iwahori` is defined in `SimilitudeIwahori`. It is the subgroup of the hyperspecial
subgroup `C.K` of elements whose coefficient matrices have all entries strictly below the
diagonal in the maximal ideal. `C.unramifiedPrincipalSeries` and
`C.IsUnramifiedPrincipalSeriesSubquotient` are defined in `SimilitudeElementaryTrace`.

## Source

For a connected reductive group `G` over a nonarchimedean local field, unramified over it,
with Iwahori subgroup `B` and minimal parabolic `P = MN`:

- W. Casselman, *The unramified principal series of p-adic groups I. The spherical
  function*, Compositio Math. 40 (1980), 387–406. Proposition 2.4 (printed p. 395): for an
  admissible representation `V`, the canonical projection `V^B → V_N^{M₀}` is a linear
  isomorphism, where `M₀ = M ∩ B`. Proposition 2.6 (printed p. 396): an irreducible
  admissible `V` with `V^B ≠ 0` embeds into an unramified principal series. Here `V_N^{M₀}`
  is nonzero and finite-dimensional, so it has a one-dimensional quotient on which `M`
  acts by an unramified character, and Frobenius reciprocity gives the embedding.
- A. Borel, *Admissible representations of a semi-simple group over a local field with
  vectors fixed under an Iwahori subgroup*, Invent. Math. 35 (1976), 233–259. Lemma 4.7
  (printed p. 248) gives the injectivity half of Casselman's Proposition 2.4.

The similitude group of a similitude model is the group of rational points of an
unramified, hence quasi-split, unitary similitude group, and `C.iwahori` is an Iwahori
subgroup of it. When the coefficient fields of the model form several orbits under the
conjugation, `S` is a product of local fields, and the group, `C.iwahori` and the
unramified principal series are products over the orbits; the theorem then follows factor
by factor, since an irreducible admissible representation of a finite product of such
groups is a tensor product of irreducible admissible representations of the factors. The
statement takes the conclusion as a subquotient, which an embedding
implies. It is stated for the whole similitude group and not for a Levi subgroup. A
nonzero vector of a Jacquet module that is fixed by a conjugate of the Iwahori subgroup of
the Levi lifts, by Jacquet's lemma for the Iwahori factorization (the surjectivity half of
Casselman's Proposition 2.4), to a nonzero `C.iwahori`-fixed vector of the representation.
The statement can therefore be applied after that lift.
