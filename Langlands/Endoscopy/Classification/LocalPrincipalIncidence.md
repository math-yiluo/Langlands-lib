# Incidence of matching classes with contracting Levi chambers

`PacketTable.GLComparison.PrincipalIncidenceStatement` is a conditional
reduction of the principal coset comparison to geometry. For a comparison
$Y$ and principal data $A$, take the given ordinary terms, descent charts,
twisted cut charts and ambient rows. Use `Y.ofRows` to take as Levi rows
all the measured restrictions of individual ambient rows. Under the
hypotheses below this system satisfies `CosetDescent`, the normalized
orbital identities for translates of individual cosets. The input field
`A.levis` plays no role.

## Incidence and deformation

Fix a reflection-invariant cut and let $I$ be its set `weyl` of relevant
labels. Use a chamber in the twisted Levi and one chamber for each of the
ordinary labels. Write $S$ and $T_i$ for their images in the ambient groups.
For a matching row, `Row.Incidence` allows two possibilities.

* Every listed twisted class misses $S$, and every ordinary class misses
  every $T_i$.
* There is a label $i$ such that every listed twisted class meets $S$
  and every ordinary class meets $T_i$ and misses $T_j$ for $j\ne i$.

Membership here means that **some** rational conjugate lies in the image,
with twisted conjugation on the source side. The target list is nonempty.
The source list can be empty. An empty $I$ forces the first case. When
two labels project to the same ordinary parabolic they still have separate
chambers, and incidence distinguishes the two labels.

`Deforms` is a condition on ambient rows whose **chosen** representatives
lie in the two specified chamber images. Each such row must belong to a
[central family](LocalPrincipalFamily.md) with the prescribed two central
elements and scalar as the values of the two continuous homomorphisms and
the factor character at the same parameter. The family may depend on the
row.

## Uniformity and normalization

`A.Chambers` requires right invariance of the Haar measures of the ambient
groups, the cut Levis and the standard ordinary Levis, and second countability
of those Levis. For each cut, twisted test and family of ordinary tests there
must be levels as in `CosetDescent`, with compact Levi preimages and a
nonzero complex scalar per Boolean label. These are fixed along the ray.
For all sufficiently large $n$ one may choose chambers, common to the rows,
satisfying the following conditions.

* `Descent.OnRay` requires a [chamber](LocalPrincipalChamber.md) on each
  side. At each point $h$ where the corresponding test is nonzero, the
  strict level condition holds at $a^nh$, where $a$ is the level's central
  element. The whole coset $a^n Vh$ belongs to the chamber and has constant
  half modulus, with $V$ the inverse image of the ambient level.
* All rows satisfy incidence. For each relevant label `Deforms` holds
  with the $n$-th powers of the central elements and the label's scalar.

The statement additionally assumes an involutive ambient twist, second
countability of the connected ordinary group and `Replete` for the ambient
rows. This last condition supplies distinctness up to rational conjugacy
and simultaneous changes of representatives with calibrated measures. Thus
an incident row can be moved into the chamber images. The central family
recovers a row in the enlarged Levi locus. The comparison on the chamber
then applies to all cosets in the tests, with the same change of indices.
Small central shifts account for the passage back to the original Levi loci.

The criterion organizes the central translation and discriminant argument
of Xu, *On the cuspidal support of discrete series for p-adic quasisplit
Sp(N) and SO(N)*, Appendix C, together with the relevant Levi labels in
Xu, *On Mœglin's parametrization of Arthur packets for p-adic quasisplit
Sp(N) and SO(N)*, Appendix A, (A.2) and the discussion after Proposition
A.4. Verifying incidence, the central families and the existence of the
levels for a particular realized system remains a separate problem.
