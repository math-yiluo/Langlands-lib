# Finiteness of `P(M)` for the standard Levi subgroups of p-adic `Sp_{2n}` and `SO_{2n+1}`

Let `G = SplitBC.points b n F` be the group of `F`-points of `Sp_{2n}` (`b = .sp`) or of
`SO_{2n+1}` (`b = .oddSO`) over a p-adic field `F`. Let `std d = SplitBC.standardParabolic F d` be its
standard parabolic decompositions, indexed by sets of cuts `d : EvenOrthogonal.Cuts n`, and let
`M_c` be the Levi factor of `std c`. Then the module shows:

- `splitBC_parabolicsWithLevi_finite F c`: the set `parabolicsWithLevi std M_c` is finite. It
  consists of the parabolic decompositions `(g P_d g⁻¹, g M_d g⁻¹, g N_d g⁻¹)` with Levi factor
  `g M_d g⁻¹ = M_c`, and the module counts the pairs `(P, N)` of parabolic subgroup and
  unipotent radical. This is Arthur's set `P(M)` for a standard Levi subgroup.

Auxiliary results:

- `finite_cuts n`: there are finitely many sets of cuts in rank `n`, since a set of cuts is
  determined by its set of ends, a subset of `{0, …, n}`.
- `finite_signed n`: there are finitely many signed permutations of `Fin n`, since one is
  determined by its permutation and its sign vector.
- `splitBC_read_mul`, `splitBC_read_one` and `splitBC_read_injective` show that
  `(BC.frame F b n).read` is multiplicative, sends `1` to `1`, and is injective. It sends
  each element of `G` to the underlying square matrix of its image under the inclusion
  into the general linear group.
- `conjugateSubgroup_mul_of_forall hm`: if `x ↦ m⁻¹ x m` preserves a subgroup `L`, then
  conjugating `L` by `j m` gives the same subgroup as conjugating it by `j`.

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3. There `P(M)` is the finite set of
parabolic subgroups with Levi component `M`. For a standard Levi subgroup it is in bijection
with a set of Weyl chambers.

## Proof of `splitBC_parabolicsWithLevi_finite`

Let `T` be the set of pairs `(j P_d j⁻¹, j N_d j⁻¹)` where `d` is a set of cuts and `j ∈ G`
reads as the Tits matrix `matrix (BC.kind b) F a` of a signed permutation `a : Signed n`.
In the odd orthogonal case `BC.kind .oddSO = .odd`, the monomial matrix can have nonzero
entries other than `±1`. For fixed `(d, a)` there is at most one such `j`, because the
reading is injective. So `T` is a finite union of subsingletons, hence finite.

Let `Q` be an element of `parabolicsWithLevi std M_c`, written as `g (std d) g⁻¹` with
`g M_d g⁻¹ = M_c`. Then `g` carries `M_d` onto `M_c` (`CarriesConnected`). The classification
of the rational Levi transporter for `Sp_{2n}` and `SO_{2n+1}`
(`ClassicalTits.BC.classification`) gives `a : Signed n` and `m ∈ M_d` with
`read g = matrix (BC.kind b) F a * read m`. Put `j = g m⁻¹`. Since the reading is multiplicative,
`read j = matrix (BC.kind b) F a`. The element `m` lies in `M_d ≤ P_d`, so `x ↦ m⁻¹ x m`
preserves `P_d`. It also preserves `N_d`, because `M_d` normalizes `N_d` (`levi_le_normalizer`).
By `conjugateSubgroup_mul_of_forall`, conjugating `P_d` and `N_d` by `g = j m` gives the same
subgroups as conjugating them by `j`. Hence `(Q.P, Q.N) ∈ T`.

Finally, `Q ↦ (Q.P, Q.N)` is injective on decompositions with Levi factor `M_c`
(`LeviParabolic.ext_of_eq`), and its image lies in the finite set `T`
(`Set.Finite.of_finite_image`).
