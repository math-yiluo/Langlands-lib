# Unbounded spherical characters for a split simply connected group

`Langlands.Hecke.splitSphericalCharacterUnbounded` proves
`Langlands.Hecke.SplitSphericalCharacterUnboundedStatement`.
Let $G$ be simply connected with a split maximal torus and nontrivial
points as a group scheme over a nonarchimedean local field $F$. Let $K$
be the compact open subgroup of integral points of the given integral
model with connected reductive special fiber. With Haar measure normalized
by $\nu(K)=1$, every complex algebra character $\chi$ of the $K$-corner
and every real $C$ admit an element $f$ in that corner with

$$
  C\,\operatorname{Re}((f^* f)(1)) < |\chi(f)|^2.
$$

## The subgroup and the building

The proof uses `BruhatTits.Cartan.exists_datum_special_modelHom` to write
$K$ as the compact stabilizer of a translate of a special apartment point.
The common norm kernel is the whole group because semisimplicity makes
all rational characters trivial. Thus $K$ contains the corresponding
conjugate of the full fixer. Conjugacy of maximal split tori identifies
the building torus as a maximal torus. The hypotheses on splitness and
nontriviality exclude anisotropy, so semisimplicity gives a nonempty
relative root system.

`SphericalTranslation.building_data` supplies the translation operators
inside a smaller compact open corner. It uses the integer levels of the
split roots at the special point, a chamber incident to the point, and
the affine Iwahori Tits system. The uniform simple indices give the
normalized gallery relations. The chosen conjugation carries the chamber
subgroup into $K$ and places representatives of the relevant wall
reflections in $K$. The details appear in `SphericalBuilding` and
`SphericalSectorCriterion`.

## The contradiction

Local reductive unimodularity gives right invariance of the given Haar
measure and hence inversion invariance. The proof uses second countability
of the rational point topology for regularity. The normalization by $K$
requires no additional rescaling in the argument.

Apply `SphericalTranslation.unbounded` with irreducible admissibility
from `CuspidalSupport.rationalPointsIrreducibleAdmissible`. This realizes
$\chi$ on the fixed line of an irreducible smooth representation. The
wall and translation relations on its finite-dimensional chamber fixed
space give a coefficient on the powers of a translation $T$ of the form
$wz^n$ with $w\ne0$ and $|z|\ge 1$. A square bound on $\chi$ would pass
to this coefficient. But the powers are orthogonal with equal square
norm, so on $\sum_{n=0}^{N-1} z^{-n}T^n$ the square norm grows at most
linearly while the squared coefficient is $N^2|w|^2$. This is the local
obstruction proved in `SphericalCriterion`, `SphericalTranslation`, and
`SphericalSquareBound`.
