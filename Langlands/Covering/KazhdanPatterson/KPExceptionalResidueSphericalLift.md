# Spherical lifts through the compact-finite exceptional residue

`KPSphericalResidueLifting D F θ` says that for each set of places $X$ and
$L=D.\mathrm{liftedLevelAway}(X)$, every right $L$-invariant function in
the complex span of $\theta(F)$ is $\theta(f)$ for a right $L$-invariant
$f\in F$. Here $F$ is a submodule of functions on the cover. The predicate
makes sense for an arbitrary map $\theta$ on the ambient function space.

`IsKPExceptionalResidue.exists_spherical_lift_kFinite` proves this for
$F=$ `kpArchimedeanFiniteEisensteinSections` and the exceptional residue
of an Eisenstein continuation on $F$. It uses the restricted product cover
with finite coefficient group killed by the covering degree, the local
projection and level hypotheses of the section space, a rational splitting,
an Eisenstein character and exponent, agreement with flat Eisenstein series
in the dominant chamber, pointwise meromorphy on the common domain, and
meromorphy on the plane of the normalizing functions for positive roots.

This is a consequence of the finite translation and linearity properties of
the residue. It allows one to study spherical residual Whittaker coefficients
by first choosing spherical inducing sections.

* `finite_rightTranslation_liftedLevelAway` shows that each finite-level
  function has finite orbit under $L$. Every element of $L$ projects to the
  identity at infinity and to the standard integral group at finite places.
  Apply `exists_kpFiniteCompactRepresentatives` to the right stabilizer of
  the function. Every translate in the orbit agrees with a translate by
  one of the resulting finitely many representatives.
* `exists_invariant_lift_of_finite_orbit` uses linearity on $F$ to lift a
  vector in the span to a single section. Equivariance and invariance of
  the vector imply that all sections in the orbit of this lift map to
  the same vector. Their arithmetic mean is still a lift. Right translation
  permutes the summands, so the mean is invariant.
* `IsKPExceptionalResidue.map_add_smul_kFinite` supplies linearity on $F$.
  The common domain is dense by meromorphy at the zero section. Together
  with meromorphy of the normalizing functions this gives a nontrivial
  residue filter. Thus `kpExceptionalResidue_kFinite_rightTranslation_of_infinite_eq_one`
  supplies equivariance, and finite translation preserves $F$.
