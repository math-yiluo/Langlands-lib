# The rotation-parahoric orbital recurrence in fixed coordinates

The rotation-parahoric comparison of Waldspurger, *Sur les intégrales
orbitales tordues pour les groupes linéaires : un lemme fondamental*, VI 4
(printed pp. 885–886), gives the orbital test comparisons used in VII 2
(printed p. 887). The test at the lower point is normalized by its
parahoric volume. Its restriction coordinates use prescribed bases, as
in II 1 (printed p. 856), for every upper block shape.

`HoweFactorizationFixedOrbitalRecurrenceStatement` concerns an upper
element given by multiplication by \(\delta y\), where \(\delta\) is
minimal in \(D=F(\delta)\) and \(y\) is a principal unit. The extension
\(E/F\) is unramified, the character \(\kappa\) has kernel
\(N_{E/F}(E^\times)\), and the upper rank is less than the residue
characteristic. Set \(M=ED\) and
\(f'=f(D/F)/\gcd([E:F],f(D/F))\). Prescribed integral bases for \(M/D\)
and \(K/M\), with \(\delta y\in K^\times\), give a single matrix
\(z_0\) for restriction of multiplication by \(y\) to \(D\).

For regular upper elements, the statement takes compatible Haar and
quotient measures on the two groups, with the centralizer measures
having the same pushforward into the upper group through the fixed
commutant coordinates. These measures are supplied before the shape
\(\alpha\) of the upper test. The weighted orbital integral of that
test vanishes if some part of \(\alpha\) is indivisible by \(f'\).
When all parts are divisible by \(f'\) and the upper orbit function is
integrable, the upper integral equals the
\(\kappa\circ N_{D/F}\)-orbital integral at \(z_0\) of the lower
normalized parahoric test. The lower parahoric has parts
\([M:D]\alpha_i/f'\).

`howeFactorizationFixedOrbitalRecurrence` takes the vanishing and the
shape-dependent comparison from
`howeFactorizationRotationOrbitalRecurrence`. In the divisible case,
`howeFactorizationLowerOrbitalTransportInBases` gives an integral
conjugator from the lower representative \(z\) for this shape to \(z_0\).
The conjugator identifies the two coordinate maps on the full commutant.
Consequently, pulling the fixed stabilizer Haar measure back from
\(z_0\) to \(z\) gives the pushforward identity required by the
shape-dependent comparison. The proof chooses a compatible quotient
measure at \(z\) and uses the scaling theorem for compatible measures
with both scalars equal to one to identify its pushforward with the
fixed quotient measure at \(z_0\). The determinant character is one on
the integral conjugator, so the transport preserves the orbital value
of the same lower test.
