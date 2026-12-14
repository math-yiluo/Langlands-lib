# The centred two-block line at a finite place

For ordered block ranks $r+1,t+1$ and parameter $z$, let $d_i$ be `twoBlockDirection r t i`. The twist at a determinant of valuation one is $u_i=\exp(-\log(q) z d_i)$. In the local application $q$ is the residue cardinality. The formulas use the exponential directly and allow an arbitrary real $q$ in Lean.

`twoBlockLineTuple` orders the entries $u_i a_{ij}$ by the standard coordinates of the upper block parabolic. The local convention indexes each block by its predecessor rank, while `twoBlockLineEigenvalues` uses a length-one interval of the corresponding rank. `twoBlockLineTuple_block` restricts the ordered tuple back to a block using the inverse index equivalence. `ofTuple_twoBlockLineTuple` uses the induced equivalence on dependent sums to identify the resulting multiset with `twoBlockLineEigenvalues`, preserving repetitions.

`IsTwoBlockLineSection` requires right spherical invariance. On a parabolic point with Levi blocks $c,d$, the function must have the form
$$
\delta^{1/2}(c,d)\,\chi_{u_0}(\det c)\chi_{u_1}(\det d) C(c,d),
$$
where the two separate families of slices of $C$ satisfy the spherical Hecke equations for the original tuples. Here $\chi_u$ is the unramified character sending a uniformizer to $u$.

The theorem `IsTwoBlockLineSection.eigenfunction` is a specialization of `isSphericalHeckeEigenfunction_twoBlock`. For each slice, the other character acts by a constant and the determinant twist scales the spectrum by the required $u_i$. The two tuple identities then give the centred spectrum for the ambient group. This argument assumes the parabolic restriction formula and the two slice equations.
