# Central averaging on orbital classes

Arthur, *A stable trace formula III*, §4, proof of Lemma 4.3, pp. 56–57,
estimates the local coefficients in a quotient of the height group.
The model for averaging an output on orbital classes is the second
unnumbered central integral in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue* II, VIII.2.2, p. 958, following the input
integral on p. 957 after (1). The appeal on p. 958 to VIII.1.6(3)
concerns compactness in the central variable. Here we derive the map
for ordinary orbital classes on an explicit subspace. Its construction
is independent of the choice of representative of the output being
averaged. Application to a stable recursion would also require
compatibility of that recursion with changes of the input lift.

For a height chart \(D\) with orbital distributions \(O_i\) at heights
\(h_i\), `OrbitalTranslation` requires
\[
 h_{zi}=h_i+D_{\rm lin}(z),\qquad
 O_{zi}(L_z f)=O_i(f),\qquad L_z f(g)=f(z^{-1}g).
\]
The translation law for slices then gives `IsCentralTranslation` on
equivariant almost compact tests. Let \(q\) project to height cosets for
a closed central subgroup \(Z\) with compact linear height fibres.
`cosetClasses` is the image of `cosetTests` in the almost compact
orbital quotient. Finite projected support of the orbital values is
sufficient when the projection is injective on each coset. Indeed,
`exists_representative_ambientHeight` realizes the same support bound
on a test, so `mem_cosetTests_of_finite` applies.

For such a representative \(\phi\), `exists_cosetKernel` realizes
\[
 K(g,z)=1_{D(g)=x}\,\omega(z)\phi(zg)
\]
as a Schwartz–Bruhat function. On the coset of \(x\) choose a compact
test \(f\) agreeing with \(\phi\). Sum `shiftKernel` on the cuts of
\(f\) at the finitely many heights of its support. A summand at \(b\)
can contribute only when \(D(zg)=b=x+D_{\rm lin}(z)\).

Set \(x=h_i\). Applying \(O_i\) in the first variable gives a
Schwartz–Bruhat function on \(Z\). Translating its slice by \(z\)
identifies that function with the integrand below. Distribution
Fubini proves the orbital formula for the average with the original
Haar measure \(dz\),
\[
 (A a)(i)=\int_Z\omega(z)\, a(zi)\,dz .
\]
The integral is absolutely convergent. Equal original classes give equal
values at every \(zi\), hence equal averages by separation on the central
quotient. `orbitalPeriodization` uses a section of the surjection onto
`cosetClasses` and this equality to prove linearity. The formula for
the resulting map is `eval_orbitalPeriodization`.

Finally, take the chart group to be a discrete subgroup \(L\) of a
finite-dimensional real normed space. On `heightClasses` with the identity
height identification, the linear estimates imply norm decay by
`rapid_iff_linear`. For forms in `matchingForms`, `rapid_centralAcAverage`
applies to a representative, with the volume of the central height kernel
as in `CentralPeriodization`. This proves `rapid_orbitalPeriodization`
for any section of the quotient by `centralPeriods`.
