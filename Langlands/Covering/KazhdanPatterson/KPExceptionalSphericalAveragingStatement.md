# The spherical averaging formula for the unramified exceptional representation

`KPExceptionalSphericalAveragingStatement` states Kazhdan–Patterson Theorem
I.4.3. Averaging the translate of a spherical vector over the lifted integral
upper unipotent subgroup gives a scalar multiple of the spherical vector for
every weakly dominant element of the centre of the covered torus. This module
contains the statement only.

## The cover and the inducing datum

As in `KPExceptionalFixedVectorStatement`, let \(F\) be a nonarchimedean local
field with a primitive \(n\)-th root of unity, \(r>0\), and \(|n|_F=1\) for the
residue-normalized absolute value. The statement takes the arithmetic Hilbert
symbol \(H\) or its inverse and forms the parameter-\(c\) cover
`steinbergKPCocycle` of \(\mathrm{GL}_r(F)\) from the central Steinberg kernel
and a homomorphism to \(\mu_n(F)\) that sends each root defect at \(x,y\) to
\(H(x,y)^{-1}\). The diagonal hypothesis `hσ` is the formula of
`steinbergKPCocycle_diagonal`.

`KPExceptionalSphericalAveragingAtCover` takes splitting data \(D\) with the
restrictions of `IsKPNormalizedIntegralSplitData` from Proposition 0.1.3. Its
lift has range \(K^*\). The genuine inducing datum \(P\) has exceptional,
unramified and normalized central character \(\omega\). A lift \(g\in K^*\)
of the longest permutation \(w_0\) gives the Weyl-transported datum
`P.weylTwist` with central character \({}^{w_0}\omega\). For a Haar measure
on the inversion subgroup and an intertwiner realizing the standard integral,
the image `kpPrincipalSeriesIntertwinerImage` is \(V_0(\omega')\) in
Theorem I.2.9.

## The formula

Put \(N_0=N_+^*\cap K^*\), the intersection of `kpBorelRadical` with
`D.lift.range`. For every Haar probability measure \(dn\) on \(N_0\), every
\(K^*\)-fixed \(v_0\in V_0(\omega')\), every weakly dominant element \(z\) of
the centre of the covered torus, and every complex linear functional \(\ell\)
on \(V_0(\omega')\), the formula is
\[
\int_{N_0}\ell\bigl(\pi_0(nz)v_0\bigr)\,dn
= {}^{w_0}\omega(z)\,\delta_B^{1/2}(z)\,\ell(v_0).
\]
Weak dominance means \(\lvert z_i/z_j\rvert_F\leq 1\) for all \(i<j\), using
`kpTorusCoordinates`. The factor \(\delta_B^{1/2}\) is
`kpBorelHalfModulus`.

The source writes \(h\in\widetilde H_n\widetilde Z\) for the centre of the
covered torus (p. 57). It gives an identity of vectors with factor
\({}^{w_0}\omega(h)\mu(h)\), where \(\mu=\delta_B^{1/2}\). The smooth action
makes \(n\mapsto\pi_0(nz)v_0\) locally constant on the compact group \(N_0\),
so its average is the finite sum of its values weighted by their fibre
masses. Applying all linear functionals expresses the same vector identity.
At \(h=1\) the integrand is \(v_0\), and for the source's nonzero vector the
formula forces \(dn\) to have total mass one. The source chooses \(v_0(1)=1\).
Homogeneity gives the formula for every vector on the \(K^*\)-fixed line,
including zero. The additive character from the surrounding Whittaker
formulas does not enter the averaging identity.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), Theorem I.4.3 and the definition of weak dominance on printed p. 87
(PDF p. 54), with the argument on printed pp. 88–89 (PDF pp. 55–56).
The canonical integral lift is in Proposition 0.1.3, printed p. 44, and the
exceptional image and its fixed vector are in Theorem I.2.9, printed
pp. 72–73. Literature ID `kazhdan-patterson-1984-metaplectic-forms`, SHA-256
`0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
