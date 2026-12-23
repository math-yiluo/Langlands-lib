# Whittaker heredity geometry for a standard rational parabolic

In AGIKMS, the proof of Theorem D.2.1 uses heredity to locate the
generic constituent in normalized induction. `RationalHeredityStatement`
supplies `InducedWhittaker.Cells`, the geometric input to that argument,
for a connected reductive group over a nonarchimedean local field.

Let \(i:T\hookrightarrow G\) be a maximal split torus and let \(\nu\)
be a generic cocharacter of \(T\). Use the relative simple roots for
which \(\nu\) is positive. Let \(\zeta\) pair nonnegatively with these
simple roots, and take a rational normalizer point \(w\) such that
\(-w^{-1}\zeta\) also pairs nonnegatively with them. The latter is the
`associatedOppositeCocharacter` of \(w,\zeta\).

Write \(P=MN\) for the dynamic parabolic of \(\zeta\) on rational
points and \(U\) for the dynamic unipotent radical of \(\nu\).
Use `RationalWeyl.datum` for the actual subgroups, projection \(q\)
and positive half modulus. Let \(\chi:U\to\mathbb C^\times\) have open
kernel and be nontrivial on every simple relative root subgroup.
For the Levi take
\[
V=M\cap wUw^{-1}, \qquad \psi(m)=\chi(w^{-1}mw).
\]
These are `RationalHeredity.part` and the character obtained by
composition with `RationalHeredity.back`.

Then \(P,U\) are closed, some compact set \(C\subseteq G(k)\) satisfies
\(PC=G(k)\), and every compact subset of \(U\) lies in a compact
subgroup. The kernel of \(\chi\) is open and
`Whittaker.HeredityGeometry` holds with \(q,\delta_P^{1/2},\chi,V,\psi\).
The result specifies the transported character. Applying it to a
separately chosen Levi datum requires identifying that datum with the
one displayed here.
