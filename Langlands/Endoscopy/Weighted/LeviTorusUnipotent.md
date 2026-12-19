# The unipotent subgroups of the chambers of a Levi torus

This file builds, for a root realization `Rr : RootRealization i R` of a split
torus `i : A₀ → G` and a torus `f : A → A₀`, a family of subgroups of
\(G(F)\) indexed by sets of roots that satisfies `RealizesUnipotent`: at the
chamber of a regular cocharacter \(\nu\) of \(A\) it is the group of rational
points of the dynamic unipotent subgroup \(U_G(\nu\circ f)\). In Waldspurger,
*À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.3,
these are the unipotent radicals \(U_P\) of the parabolic subgroups \(P\) with
Levi component \(M\), indexed by the chambers of \(\mathfrak a_{\tilde M}\).
The source takes them as given; the file proves that the chamber determines
the group and that every chamber contains a cocharacter, which is what the
definition by chambers needs. The proofs are the standard ones: comparison
of positive roots, and approximation of a point of a chamber by a multiple of
a lattice point.

## Chambers and lattice points

- `isRegular_and_posSet_eq_of_sign`: for a point `h` that is regular in a
  subspace `a` (`IsRegular R a h`) and a point `y` of `a` with
  \(\langle\alpha,y\rangle>0\) wherever \(\langle\alpha,h\rangle>0\) and
  \(\langle\alpha,y\rangle<0\) wherever \(\langle\alpha,h\rangle<0\)
  (\(\alpha\in R\)), the point `y` is regular and has the same positive roots
  (`posSet`). A root vanishing at the regular point `h` has zero restriction
  to `a` (`restrictedRoot`), so it is orthogonal to `a` and vanishes at `y`.

In namespace `RootRealization`:

- `cocharacterVectorHom` is `vector` as an additive map on \(X_*(A_0)\), and
  `subtorusCocharacterVectorHom f` is \(\nu\mapsto\) `vector (ν ≫ f)` on \(X_*(A)\).
- `exists_regular_cocharacter_posSet_eq`: for every point `h` regular in
  `subtorusSpace f`, some cocharacter \(\nu\) of \(A\) has `vector (ν ≫ f)`
  regular with the same positive roots as `h`. Write \(h=\sum_k c_k w_k\)
  with finitely many lattice vectors \(w_k\) = `vector (ν_k ≫ f)`. The sign
  conditions of the previous point hold on a neighbourhood of
  \((c_k)\); for an integer \(D>1/\varepsilon\), the integers
  \(n_k=\lfloor Dc_k\rfloor\) give \((n_k/D)\) in that neighbourhood, and
  \(\nu=\sum_k n_k\nu_k\) has vector \(D\sum_k (n_k/D)w_k\), which has the
  same signs because \(D>0\).
- `exists_cocharacter_of_mem_parabolics`: every chamber
  `S ∈ parabolics R (subtorusSpace f)` is `posSet R (vector (ν ≫ f))` for a
  cocharacter \(\nu\) of \(A\) with `vector (ν ≫ f)` regular.

## Relative roots and unipotent subgroups

- `exists_root_vector_of_mem_relativeRoots`: every relative root \(\chi\) of `i`
  is represented by a vector \(\alpha\in R\) with
  \(\langle\alpha,\) `vector ν` \(\rangle=\langle\chi,\nu\rangle\) for all
  cocharacters \(\nu\) of \(A_0\). The vector is the Riesz representative in
  `space` of the functional `charFunctional A₀ χ` carried by `equiv`
  (from `Langlands.Endoscopy.Weighted.LeviTorusPairing`), and it lies in `R`
  by the field `roots`.
- `unipotent_eq_of_posSet_eq`: on a smooth `G`
  (`[LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]`), two cocharacters of
  \(A_0\) with the same positive roots have the same dynamic unipotent
  subgroup. Each inclusion is
  `RelativeRoot.unipotent_le_iff_positive_rootSupport_of_smooth`, whose
  condition on the relative roots follows from the previous point.
- `chamberUnipotent f S` is the rational points of
  \(U_G(\nu\circ f)\) for a chosen cocharacter \(\nu\) of \(A\) whose vector
  is regular with positive roots `S`, and the trivial subgroup when there is
  none. `chamberUnipotent_eq` says that any such \(\nu\) gives the same
  group, `realizesUnipotent_chamberUnipotent` that the family satisfies
  `Rr.RealizesUnipotent f`, and `exists_chamberUnipotent_eq` that at every
  chamber the group is \(U_G(\nu\circ f)(F)\) for some such \(\nu\).

## Normalization by the Levi subgroup

In namespace `LeviTorus`, for `V : LeviTorus Rr m δ θ`:

- `map_mem_parabolic`: the image in \(G(F)\) of a rational point of \(M\)
  lies in the dynamic parabolic \(P_G(\nu\circ f)\) of every cocharacter
  \(\nu\) of the torus. `m` represents the centralizer of the torus
  (`centralizer`), which lies in the dynamic centralizer of \(\nu\circ f\)
  (`torusCentralizer_le_dynamicCentralizer`) and hence in the dynamic
  parabolic.
- `conj_mem_chamberUnipotent`: on a smooth `G` with `E` finite dimensional,
  conjugation by the image of a rational point of \(M\) preserves
  `chamberUnipotent V.f S` at every chamber `S` of `subtorusSpace V.f`, since
  the dynamic parabolic normalizes the dynamic unipotent subgroup
  (`Dynamic.conj_mem_unipotent`).
