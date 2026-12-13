# Spectral comparison with Hecke and infinite-place tests

`KPCuspidalSpectralComparisonStatement` states a global input for
`KPCuspidalLiftedTraceIdentityStatement`. It retains the infinite-place
characters and allows other spectral terms distinguished by their
unramified eigenvalues. This module gives no proof of the comparison.

## The family and its coefficients

The hypotheses through the number field cover, its local topologies, the
finite quotient measure, the cuspidal realization `S`, the large finite set
`V`, the local components with character lifts and their Haar measures are
those of `KPCuspidalLiftedTraceIdentityStatement`. In particular the cover
satisfies `KPMezoAssumptionOne`. The realization is spherical at infinity,
metic at every finite place and trivial on the split centre. The choice of
`V₀` precedes all local tests, lifts at `V` and decompositions.

Take any pairwise orthogonal set `B` of irreducible subrepresentations of
the quotient right action whose closed sum is the discrete part. Index by
`ι` precisely the members of `B` which are genuine for `ε` and lift to `S`
at every finite place outside `V`. This counts actual summands, including
separate copies of equivalent representations. At `v` in `V` the statement
requires irreducible admissible isotypic components `π i v` of these
summands. For a tuple `f` of Schwartz–Bruhat functions on the local covers,
write

\[
 c_f(\mathrm{some}\ i)=\prod_{v\in V}\Theta_{\pi_{i,v}}(f_v),\qquad
 c_f(\mathrm{none})=-\prod_{v\in V}\Theta_{\widetilde\tau_v}(f_v).
\]

Both products use the prescribed Haar measures. The negative term uses the
given lifts of the local linear components.

## The identity

`KPHeckeSpectralComparison` specifies the following data and equality.
For each index `k` of `Option ι` take an irreducible unitary representation
of `InfiniteAdelicGL K r` with integrated operators `A k g` for smooth
compactly supported `g` and a common Borel Haar measure. Put
\(d_{f,g}(\mathrm{inl}\ k)=c_f(k)\operatorname{tr}(A_k(g))\).
An auxiliary family `J` has arbitrary complex coefficients
\(d_{f,g}(\mathrm{inr}\ j)=b(f,g,j)\). For each finite place `w` outside
`V` there is a complex algebra `R w` and each index has a character
\(\chi_{k,w}\) of it. Values on each element are uniformly bounded in the
index, and another element realizes the complex conjugates simultaneously.
All left indices have the same eigencharacters. Every right index differs
from that system somewhere. For every `f,g`, every finite set `T` of
outside places and every family of elements `h w`, the unconditional sum

\[
 \sum_{k\in(\mathrm{Option}\,\iota)\sqcup J}
 d_{f,g}(k)\prod_{w\in T}\chi_{k,w}(h_w)
\]

exists and equals zero. The statement only requires the character data and
the integrated operators with these properties. It gives no identification
of `R w` with a particular Hecke algebra or of the infinite-place actions
with restrictions of the summands. In particular it allows `J` to be empty.

## Mathematical origin

The model is P. Mezo, *Comparisons of general linear groups and their
metaplectic coverings II*, §13, printed pp. 574–575 (PDF pp. 51–52), the
separation preceding (46), equation (47) and the display in the proof of
Theorem 13.1 (iii). The registered source `mezo-2001-comparisons-metaplectic-II`
has SHA-256 `51e9a97c6b1a71a617487b57629ff6f4976a365054eb3c7f777aa6dea6554996`.

This is a derived formulation. In a comparison of the two spectral sides,
move the linear terms to the other side with a minus sign. Spherical tests
outside `V` give products of eigenvalues. The linear cuspidal term and its
covering fibre are the left indices. The other terms, including any
remaining Levi contributions, go into `J` provided they differ at an
outside place. The justification that no proper Levi term has the given
eigenvalues is a substantive part of the comparison, as in the proof of
(ii). So are matching the prescribed local lifts, identifying the fibre by
local character lifting and treating all archimedean spectral parameters.
Mezo compares at fixed infinitesimal-character norm. Using the full
spectrum here requires accounting also for the other norms and proving
convergence for the indicated tests. The statement has no hypothesis of
Mezo's Assumption 2. The source alone does not establish this formulation.

The algebra conditions are those used in `BoundedCharacterSeparationStatement`.
For unitary spherical actions they model the operator norm bound by the
integral of the absolute value and conjugation by the Hecke involution.
The infinite-place tests use `ArchimedeanUnitaryCharacterSeparationStatement`'s
ordinary linear group. This models the split infinite-place comparison in
the odd degree setting (and the identity cover in degree one).
