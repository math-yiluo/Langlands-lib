# Joint Hecke eigenvectors on interval centre spaces

`intervalEigenvalues` packages the translated interval Satake multiset in the
ambient rank. Each phase is a unit. The casts preserve the multiset of complex
values used by `intervalUnramifiedSpectrum`.

Suppose a field of vectors has a fixed joint eigenvalue system for the standard
spherical Hecke elements when these elements act by the scalars of the
translated intervals. There are finitely many standard elements. At almost
every centre and at each nonzero vector, cancellation of the vector identifies
the entire standard scalar system with the fixed one
(`ae_intervalEigenvalues_eq_on_ne_zero`). The standard scalar system determines
the Satake multiset. `ae_eq_zero_of_intervalHeckeEigenvector` assumes that the
almost-everywhere statements are for an additive Haar measure on the interval
centre space, that there are at least two intervals, that the interval lengths
and block ranks are positive, and that `q > 1`. In the spectral application `q`
is the residue cardinality. Under these hypotheses the field vanishes almost
everywhere, by `ae_eq_zero_of_intervalUnramifiedSpectrum_eq_on_support`. The
Haar hypothesis is necessary: for two intervals of length and rank one with
the point mass at the zero centre, a constant field satisfies all the Hecke
equations for the multiset of the two base values.

For the discrete extraction, `intervalSpectralComponent_eq_one_of_hecke` takes a
continuous linear map from the ambient representation to the fixed-fibre `L²`
space of the interval centre space, for the same additive Haar measure. The map
is nonzero on an irreducible subrepresentation and its kernel there is
invariant. The kernel is also closed, so every nonzero vector in the
subrepresentation has a nonzero component. Suppose the component of a nonzero
vector of the subrepresentation obeys the Hecke equations above almost
everywhere for that measure. With positive lengths and ranks and `q > 1`, the
null-fibre argument forces one interval. Its centre space is zero-dimensional
and its multiset at zero agrees with the fixed Hecke eigenvalue multiset. The
same component can be tested with different eigenvectors at different places.

These are implications under the stated spectral component and Hecke
action hypotheses. For the application to §II.3, the local field and
its residue cardinality enter the scalar formula and the phase,
respectively.

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. 22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`,
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
Section II.3, pp. 647–649 (PDF pp. 44–46).
