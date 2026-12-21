# Maps and subgroups of multiple groups

James Arthur defines homomorphisms and Levi subgroups in *On the transfer
of distributions: weighted orbital integrals*, §1, pp. 8–10
(`arthur-1999-transfer-distributions-weighted-orbital-integrals`).
The weak isomorphism and common central torus conventions are from
*A stable trace formula I. General expansions*, §4, pp. 51–52 and 55–56
(`arthur-stable-trace-formula-I`). The field has characteristic zero.

## Comparing frames

`ComponentMap` gives a map of indices \(i\mapsto r(i)\) and
\(F\)-homomorphisms \(\theta_i:M_i\to G_{r(i)}\). Its map on rational
points is `onPoints`. For frames \(f,h\) the condition `Intertwines` means
\[
\theta_i\psi^f_{ij}=\psi^h_{r(i)r(j)}\theta_j
\]
on every test scheme over the algebraic closure. A weak isomorphism has
bijective \(r\), component isomorphisms and such a pair of frames.
`MultipleHom` supplies lifts from the simply connected covers of the
derived groups to the respective covers in the target. The lifts commute
with the maps to the original groups. For a **single** pair of frames one
requires both the displayed identity and
\[
u^h_{r(i)r(j)}(\sigma)=\theta_{i,\mathrm{sc}}(u^f_{ij}(\sigma))
\]
for all \(i,j,\sigma\). There is no invertibility condition on a homomorphism.

## Levi components

`IsLeviIn` factors an inclusion through an \(F\)-parabolic as a rational
Levi subgroup. For \(M_i\) in an ambient component, `leviIndices` gives
the set \(I(M_i)\) of components to which an ambient frame can carry it
as an \(F\)-Levi. The frame may depend on the target component. The
transported image and the rational Levi image must agree on all test
schemes over the algebraic closure. `LeviEmbedding` requires an injective
map on components whose range equals this set for **each** source
component, together with the rational Levi condition and the full
homomorphism condition. In particular, proper subsets of ambient indices
are allowed.

## Central embeddings

`CentralTorus` specifies one induced torus and a closed central embedding
in every component. Each frame must identify the images pointwise via
the given embeddings. `LeviEmbedding.RespectsCenter` expresses the same
requirement for passage from a Levi to its ambient group, allowing a
specified isomorphism of the two torus models. `CentralExtension` has
bijective index map and each projection is an fppf quotient with the
specified central image as its scheme-theoretic kernel. This imposes no
simply connectedness on the derived group of the source.

These are the algebraic conditions on multiple groups. For applications
to K-groups the K-condition and any global local product belong to the
groups on which the maps are used. This module does not choose a central
character, measures or a transfer factor.
