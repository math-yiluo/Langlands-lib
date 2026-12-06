# Parahoric orbital descent for a minimal factor

Let \(F\subseteq D\subseteq K\) be a tower with \(F\) and \(D\) finite
over \(\mathbb Q_p\) and \(n=[K:F]<p\). Take a minimal element
\(\delta\in D^\times\), a principal unit \(y\in\mathcal O_K^\times\), and
put \(d=\operatorname{ord}_D(\delta)\). Write \(e\) and \(f\) for the
ramification index and residue degree of \(D/F\).

`howeFactorizationOrbitalReduction` first chooses \(F\)-linear coordinates
on \(K\) taking \(\mathcal O_K\) to \(\mathcal O_F^n\). The change from any
given integral coordinates belongs to \(\mathrm{GL}_n(\mathcal O_F)\).
In the chosen coordinates let \(\gamma\) act by multiplication by
\(\delta y\). For any block shape \(\alpha\) of size \(s\) with \(es=n\),
use the rotation coset of the \(e\)-fold repeated shape with exponent
\(ds\). If some block of \(\alpha\) is indivisible by \(f\), the weighted
orbital integral of any scalar multiple of the coset indicator vanishes.

If every block is divisible by \(f\), the commutant of \(D^\times\) is
identified with \(\mathrm{GL}_{[K:D]}(D)\) using a \(D\)-basis.
`howeFactorizationIntegralOrbitalReduction` also records that a vector
has integral \(D\)-coordinates in this basis exactly when it has integral
\(F\)-coordinates. The identification takes multiplication by \(y\) to its matrix in this basis
and relates the two determinants by the norm \(N_{D/F}\). When the
characteristic polynomial of \(\gamma\) is separable, the weighted
orbital integral descends to that of multiplication by \(y\) and the
parahoric indicator for \(\alpha/f\). Both indicators in the comparison
are divided by the volumes of their underlying parahorics. The comparison
uses the prescribed equality of transported centralizer measures and
compatible quotient measures. The character is continuous, trivial on
the original centralizer and parahoric, and transported through the
commutant identification. The original integrand is assumed integrable.

The proof uses \(ef=[D:F]\) to form a shape with blocks of size \(f\).
`subfieldPrincipalUnitParahoric` supplies coordinates in which
\(D^\times\) normalizes its chain and \(y\) has an upper unitriangular
integral lift modulo the maximal ideal. `padicMinimalElementParahoricData`
supplies the uniformizer decomposition of \(\delta\), a residue-field
generator, and coprimality of \(d\) and \(e\). The rank bound implies
\(e\) is prime to \(p\). The indivisible case then follows from
`weightedOrbitalIntegral_eq_zero_of_not_dvd`. In the divisible case,
the commutant coordinates identify the two parahorics and give the
determinant comparison. `subfieldCommutantIntegralCoordinates` identifies
the zeroth lattice with the vectors of integral \(D\)-coordinates.
The zeroth lattice of the composition chain is the set of vectors with
integral \(F\)-coordinates. `continuousMulEquivOfToLin`
supplies the topological group identification needed by
`weightedOrbitalIntegral_normalized_eq`.

The construction specializes the orbital descent of J.-L. Waldspurger,
*Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, VI 3–4 (printed pp. 884–886), to the minimal element and
principal unit in VII 1 (printed pp. 886–887).
