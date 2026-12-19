# Regular and wall cocharacters of a realized subtorus space

This file proves elementary linear algebra about the chambers of a root
realization (`RootRealization` in
`Langlands.Endoscopy.Weighted.CentralizerRealization`). For a subtorus
`f : A ⟶ A₀` the subtorus space `Rr.subtorusSpace f` is the real span
\(\mathfrak a\) of the vectors `Rr.vector (ν ≫ f)` of the cocharacters
\(\nu\) of \(A\). The results are used in the proof of positivity of
negative Iwasawa heights (Arthur, *The characters of discrete series as
orbital integrals*, Invent. Math. 32 (1976), Lemma 3.6; Waldspurger,
*À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009),
§4.3), where a chamber or a wall of \(\mathfrak a\) has to be met by an
actual cocharacter so that the unipotent groups and centralizers of that
cocharacter can be used.

## Restricted roots and Levi spaces

`restrictedRoot a α` is the orthogonal projection of \(\alpha\) onto
\(\mathfrak a\).

- `inner_restrictedRoot_of_mem`: for \(x\in\mathfrak a\),
  \(\langle \alpha|_{\mathfrak a}, x\rangle = \langle\alpha, x\rangle\).
- `inner_eq_zero_of_restrictedRoot_eq_zero`: a root whose restriction to
  \(\mathfrak a\) is zero vanishes on \(\mathfrak a\).
- `mem_of_isLeviSpace`: if \(\mathfrak a\) is a Levi space of \(R\)
  (`IsLeviSpace R a`, the common kernel of the roots in \(R\) that vanish on
  it), a vector \(q\) orthogonal to every root of \(R\) that vanishes on
  \(\mathfrak a\) lies in \(\mathfrak a\). This is immediate from the
  definition `leviSpaceOf`.
- `inner_restrictedRoot_eq_zero_of_isLeviSpace`: for such \(q\), if
  moreover \(\langle\alpha, q\rangle = 0\), then \(q\) is orthogonal to the
  restriction of \(\alpha\).

## Cocharacters in chambers and walls

- `RootRealization.subtorusVectorHom f` is \(\nu\mapsto\)
  `Rr.vector (ν ≫ f)` as an additive map on the cocharacter lattice of
  \(A\).
- `RootRealization.exists_int_inner_vector`: the inner product of a root of
  the realization with the vector of a cocharacter is an integer. A padding
  root is orthogonal to the realized space, and a genuine root pairs with
  cocharacters through the lattice pairing of its relative root.
- `RootRealization.exists_regular_cocharacter`: every chamber
  \(S\in\) `parabolics R (Rr.subtorusSpace f)` is `posSet R` of the vector of
  a cocharacter \(\nu\) of \(A\) that is regular. Proof: the chamber is
  `posSet R h` for a regular \(h\in\mathfrak a\); write \(h\) as a real
  combination of finitely many cocharacter vectors; the set of points with
  the same nonzero signs as \(h\) on the roots not vanishing on
  \(\mathfrak a\) is open, so rational coefficients near the real ones give a
  point in it (density of \(\mathbb Q^T\) in \(\mathbb R^T\)); multiplying by
  the product of the denominators gives an integer combination, the vector
  of a cocharacter, with the same signs. Roots vanishing on \(\mathfrak a\)
  vanish at both points, so the positive sets agree.
- `RootRealization.exists_wall_cocharacter`: if \(S\) and \(S'\) are
  chambers adjacent along \(v\) (`IsAdjacentAlong R a S S' v`), there is a
  cocharacter \(\ell\) of \(A\) whose vector is orthogonal to \(v\) and at
  which every root whose restriction is not a multiple of \(v\) is positive
  if it lies in \(S\) and negative otherwise. Proof: take regular
  cocharacters \(\nu\in S\), \(\nu'\in S'\); for a root \(\alpha_0\) of \(S\)
  restricting to \(v\), \(z=\langle\alpha_0,\nu\rangle>0\) and
  \(z'=\langle\alpha_0,\nu'\rangle<0\) are integers (the second because a
  root of \(S'\) restricts to \(-v\)); then \(\ell=-z'\nu+z\nu'\) pairs to
  zero with \(v\), and a root not restricting into \(\mathbb Rv\) has the
  same sign at \(\nu\) and \(\nu'\) by adjacency, hence that sign at the
  positive combination \(\ell\).
