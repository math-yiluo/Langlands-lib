# Restriction coordinates of the descended multiplication operator

Let \(K\) be a field containing \(M\supseteq D\supseteq F\).
Give \(K\) integral \(F\)-coordinates, and endow the coordinate space
with the resulting \(D\)-action. Suppose an element of the commutant
of \(D^\times\) acts by multiplication by \(a\in K^\times\), and its
matrix in an integral \(D\)-basis of the coordinate space is \(y\).
Fix integral bases for \(M/D\) and \(K/M\). The theorem
`howeFactorizationLowerRestriction` identifies \(y\), after aligning
the ranks, with the restriction of the multiplication matrix over
\(M\) up to conjugation over \(\mathcal O_D\).

The proof transports the \(D\)-basis of the coordinate space to
\(K\). The two integral coordinate conditions identify the lattice
in the transported basis with \(\mathcal O_K\). Evaluating the
commutant action on the basis vectors gives the entries of the
multiplication matrix. The conclusion follows from
`integralRestrictionMultiplication` after reindexing the basis.

The coordinate comparison is used in the chain-compatible
identifications of J.-L. Waldspurger, *Sur les intégrales orbitales
tordues pour les groupes linéaires : un lemme fondamental*, VI 4 and
VII 1 (printed pp. 885–887).
