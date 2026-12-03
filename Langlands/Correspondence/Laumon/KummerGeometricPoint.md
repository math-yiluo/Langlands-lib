# The Kummer line at a separably closed point

Let \(k\) be a finite field, \(\ell\) a prime, and \(\zeta_0\) a primitive \(n\)-th root of
unity in \(k\), for \(n>0\). Let \(\chi\) be a character of \(\mathbf Z/n\) with values in
\(\overline{\mathbf Q}_\ell\). Take a morphism \(s\) from the spectrum of a separably closed
field \(\Omega\) to the punctured line over \(k\).

The order \(n\) maps to a unit in \(\Omega\), so the punctured coordinate at \(s\) has an
\(n\)-th root in \(\Omega\). The isomorphism between \(\Omega\) and the global sections of
its spectrum transports this root to the section required for a lift to the Kummer cover.
`kummerLineGeometricPointIso` applies `condensedKummerLinePullbackIso` to that lift to identify
the pulled-back line with the regular coefficient module. Exactness of inverse image,
compatibility with the degree-zero embedding, and the identification of the regular module
in degree zero with the monoidal unit give `derivedKummerLineGeometricPointIso`.

The construction specializes the cover trivialization in
[ArithmeticKummerPoint](ArithmeticKummerPoint.md) to a separably closed point.
It uses the Kummer cover from Laumon 1987, Remarque (1.1.3.7), p. 140.
