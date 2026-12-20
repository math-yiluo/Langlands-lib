# Proof of the limit along a square ray

`regularRay` proves `RegularRayStatement` by applying `orbitalLimit`, the
proof of `OrbitalLimitStatement` in `Langlands.Endoscopy.Tempered.OrbitalLimitProof`,
to the sequence \(R_n=\) `OrbitRow.ray` with the finite cone
\(N=\chi^{-1}(\chi(0))\). Finite dimensionality of \(Y\) over \(F\) supplies
the Hausdorff, locally compact and totally disconnected topology that
`orbitalLimit` requires: the module topology is that of \(F^n\) under a
choice of coordinates.

Write \(\rho\) for `dilationRadius s` and \(d\) for the regular dimension.
Unfolding `OrbitRow.ray` gives
\(R_n(f)=(\rho^d)^n\sum_i w_i\,I_i(f(s^{2n}\,\cdot))\), where \(I_i\) is
the quotient integral of the \(i\)-th term.

**Invariance.** Compatibility of the quotient measure makes right
translation by \(g^{-1}\) on \(G_{x_i}\backslash G\) measure preserving. On
the orbit map \(q\mapsto q^{-1}x_i\) it corresponds to the left action of
\(g\), which commutes with the scalar dilation. Hence each \(I_i\), and so
each \(R_n\), is invariant under translation by \(G\).

**Concentration.** Let \(K\) be compact and disjoint from \(N\). Its image
\(\chi(K)\) is compact, hence closed, and does not contain \(\chi(0)\). Since
\(s^{2n}\to0\), each of the finitely many points \(s^{2n}x_i\) tends to zero,
and by continuity \(\chi(s^{2n}x_i)\) eventually lies outside \(\chi(K)\).
By invariance of \(\chi\) and commutation of the action with scalars, the
whole dilated orbit \(s^{2n}Gx_i\) then misses \(K\). A test vanishing
outside \(K\) therefore has vanishing dilated orbital integrals, so
eventually \(R_n\) lies in `supportedOn` of the complement of \(K\).

**The shift.** Take \(\sigma f(y)=\rho^d f(s^2y)\). Then
\(R_{n+1}(f)=R_n(\sigma f)\). Square homogeneity of a distribution \(L\) of
dimension \(m\le d\), applied to the test \(y\mapsto f(s^2y)\), gives
\(L(\sigma f)=\rho^{d-m}L(f)\). For the regular terms \(m=d\), so they are
fixed. For each lower term \(m<d\), so the multiplier \(\rho^{d-m}\) has
norm less than one because \(|\rho|<1\).

**Isolating tests.** For a compact open patch \(U\), the dilated
characteristic function \(y\mapsto 1_U(s^{2n}y)\) pulls back on
\(G_{x_j}\backslash G\) to the indicator of the inverse image of \(U\) under
the continuous map \(q\mapsto s^{2n}q^{-1}x_j\). Its integral is therefore
the quotient measure `OrbitTerm.slice`. Given the data of `RegularSlices` for
\(r\), the test \(m^{-1}1_U\) has regular integral one at \(r\) and zero at
every other regular orbit. Eventually every other term of the row has zero
integral, because its dilated orbit misses \(U\). The designated term
contributes \(m^{-1}\Delta_r\,a(\rho^d)^n\nu_j\{\ldots\}=m^{-1}\Delta_r m
=\Delta_r\). The sequence is thus eventually constant equal to \(\Delta_r\).
These tests supply the last hypothesis of `orbitalLimit`, which then gives
\(R_n(f)\to\sum_r\Delta_r M_r(f)\) for every test \(f\).
