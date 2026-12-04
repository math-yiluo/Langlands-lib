# Equivariant lift of the central split torus

## Setting

`F` is a nonarchimedean local field, `K = F^ur` is the actual field
`inertiaFixedField F`, and `R = fixedFieldIntegers F` is its integer ring.
`R` is a Henselian discrete valuation ring whose residue field `κ` is
algebraically closed, being an algebraic closure of the residue field of `F`.
`H` is a group scheme over `K`, and `Θ` is a group acting on `H` by `θ`.

## The data

`CentralTorusModelData D a` records, for a relative component model `D` of
`H` over `R` and a lift `a` of the action `θ` to its neutral model:

- a reductive quotient of the special fibre of the neutral model;
- a split integral torus with a closed group embedding into the neutral
  model and an action of `Θ` making the embedding equivariant;
- centrality of its residue map into the reductive quotient;
- the factorization of every central homomorphism from a split torus into
  the quotient through the residue fibre of the integral torus.

The last two fields say that the residue map is central and that every
central split torus of the quotient factors through it. The structure does
not record that the residue map is a closed immersion. In the construction
below it is one, since it is identified with the inclusion of the largest
central split torus.

`nonempty_centralTorusModelData` constructs these data when `Θ` is finite of
order prime to the residue characteristic, stated as `ringChar 𝓀[F]` not
dividing `Nat.card Θ`. The residue fields of `F` and of `R` have the same
characteristic, so the order of `Θ` is a unit in `R` and in `κ`.

The action on the neutral integral model induces an action on its special
fibre. The unipotent radical is characteristic, so the action descends to
the reductive quotient. The largest central split torus of that quotient
also inherits the action.

The quotient lift through the smooth connected unipotent kernel retains the
specified action on the central torus. The Henselian lift of this equivariant
residue embedding gives a closed split integral torus with its action. The
residue isomorphism identifies its map to the quotient with the original
central inclusion. In particular, central homomorphisms from split tori
factor through the residue of the integral torus.

The construction follows Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), Proposition 12.2.4 and Lemma 12.2.5, pp. 441–443.
