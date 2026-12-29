# Finiteness of `P(M)` for the standard Levi subgroups of p-adic quasi-split `SO_{2m+2}`

Let `G = EvenOrthogonal.MatrixModel.points m d` be the matrix model of the quasi-split even
special orthogonal group `SO_{2m+2}` over a p-adic field `F`, where `d ∈ Fˣ` is the
discriminant parameter. Let `std e = EvenOrthogonal.MatrixModel.standardParabolic F e` be its
standard parabolic decompositions, indexed by standard flags `e : EvenOrthogonal.StandardFlag m d`,
and let `M_s` be the Levi factor of `std s`. The module shows:

- `evenOrthogonal_parabolicsWithLevi_finite F s`: the set `parabolicsWithLevi std M_s` is
  finite. It consists of the parabolic decompositions `(g P_e g⁻¹, g M_e g⁻¹, g N_e g⁻¹)` with
  Levi factor `g M_e g⁻¹ = M_s`, and the proof counts the pairs `(P, N)` of parabolic subgroup
  and unipotent radical. This is Arthur's set `P(M)` for a standard Levi subgroup.

Auxiliary result:

- `finite_standardFlag m d`: over any field there are finitely many standard flags of rank `m`
  for `d`. A standard flag consists of a set of cuts (`EvenOrthogonal.Cuts m`, finite by
  `finite_cuts`) and an optional square root of `d`. There are at most two square roots, since
  they are roots of `X² - d` (`Polynomial.nthRoots 2 d`).

The proof uses `finite_cuts`, `finite_signed` and `conjugateSubgroup_mul_of_forall` from the
module `Langlands.Endoscopy.GenericIntertwining.SplitBCParabolicsFinite`.

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3, p. 80, uses `P(M)` for the set of
parabolic subgroups over `F` with Levi component `M`. Here finiteness for the matrix
model follows from the classification of Levi transporters described below.

## Proof of `evenOrthogonal_parabolicsWithLevi_finite`

Let `K` be an algebraic closure of `F`, and choose `r ∈ K` with `r² = d`
(`IsAlgClosed.exists_pow_nat_eq`). The frame `A = ClassicalTits.Even.frame m d r hr` reads an
element of `G` as its matrix in the split coordinates of `r` over `K`. This reading is
injective, multiplicative and sends `1` to `1` (`ClassicalTits.Even.Geometry.faithful`), and
the connected part of the frame is all of `G`.

Let `T` be the set of pairs `(j P_e j⁻¹, j N_e j⁻¹)` where `e` is a standard flag,
`a : Signed (m + 1)`, and `j ∈ G` reads as the Tits matrix `matrix .even K a`. For fixed
`(e, a)` there is at most one such `j`, because the reading is injective. So `T` is a finite
union of subsingletons, hence finite.

Let `Q` be an element of `parabolicsWithLevi std M_s`, written as `g (std e) g⁻¹` with
`g M_e g⁻¹ = M_s`. Then `g` carries `M_e` onto `M_s` (`CarriesConnected`). The classification
of the rational Levi transporter for quasi-split `SO_{2m+2}` (`ClassicalTits.Even.classifies`)
gives `a : Signed (m + 1)` and `n ∈ M_e` with `read g = matrix .even K a * read n`. Put
`j = g n⁻¹`. Since the reading is multiplicative, `read j = matrix .even K a`. The element `n`
lies in `M_e ≤ P_e`, so `x ↦ n⁻¹ x n` preserves `P_e`. It also preserves `N_e`, because `M_e`
normalizes `N_e` (`levi_le_normalizer`). By `conjugateSubgroup_mul_of_forall`, conjugating
`P_e` and `N_e` by `g = j n` gives the same subgroups as conjugating them by `j`. Hence
`(Q.P, Q.N) ∈ T`.

Finally, `Q ↦ (Q.P, Q.N)` is injective on decompositions with Levi factor `M_s`
(`LeviParabolic.ext_of_eq`), and its image lies in the finite set `T`
(`Set.Finite.of_finite_image`).
