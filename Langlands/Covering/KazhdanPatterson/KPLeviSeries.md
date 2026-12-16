# A spherical principal series for a genuine Levi block

Consider a tame KP cover of $\mathrm{GL}_{r+1}(F)$ with normalized integral splitting, a local field identification with a $p$-adic field, and a uniformizer. Suppose an admissible representation $\rho$ has a one-dimensional space fixed by the integral lift and scalar action of the centre by $\chi_t$. Assume that $\chi_t$ agrees with the faithful character on the kernel and is trivial on the integral part of the centre. Write $z$ for an ordering of the standard parameter of $\rho$.

`IsKPLeviSeries` describes a canonical tame inducing character realizing $z$ on the power diagonal, whose normalized principal series has central character $\chi_t$ and an integral fixed line. Under the tame Hilbert pairing and residue hypotheses and `HasKPStandardGenerators` for the chosen uniformizer, `exists_kpLeviSeries_corner` constructs such a series and proves that its character of the entire compact Hecke corner agrees with that of $\rho$. Both representations may be reducible.

## Proof

1. `isKPTameTupleCentre_of_standardParameter` evaluates the last standard Hecke operator twice. This operator is the scalar power lift of the uniformizer, so its eigenvalue is given by $\chi_t$. By `kpLinearStandardValue_eq` the same eigenvalue is the product of the entries of $z$. Both scalar characters are unramified, so equality extends to every element of $F^\times$ by writing it as a uniformizer power times a unit.
2. `exists_kpLeviSeries` now uses `exists_kpTameTupleCharacter_withCentre` from the construction of tame series with fixed centre, the central character formula for normalized induction and the fixed-line theorem. These steps do not use a regularity criterion for $z$.
3. `IsKPLeviSeries.latticeCoefficient` evaluates at the identity on the normalized fixed vector. The semi-spherical identities for scalar evaluation and the inducing character on lattice powers give the transformation law of `KPLeviLatticeParameter`. Hence the series has parameter `Eigenvalues.ofTuple z`. Finally `kpSectionCornerCharacter_eq` uses generation to give equality of the corner characters.

The point of this internal construction is to work with a scalar-valued function satisfying an explicit Borel transformation law while preserving the Hecke action on a Levi block's fixed line.
