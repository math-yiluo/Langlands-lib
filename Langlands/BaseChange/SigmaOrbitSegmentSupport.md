# The segment start in the support of a σ-orbit product

Let \(E\) be a finite extension of \(\mathbf Q_p\) with supplied local-field
topological data. It is an algebra over a field \(F\) with a topology, and its
supplied topology is the \(F\)-module topology. Let \(\sigma\) be an
\(F\)-algebra automorphism. Let \(Q\) be a smooth complex irreducible
representation of \(\mathrm{GL}_m(E)\) square-integrable modulo the centre,
and let \(P\) be a smooth complex irreducible of \(\mathrm{GL}_n(E)\)
equivalent to the normalized product of the first \(t\) successive
\(\sigma\)-conjugates of \(Q\). Here \(m,t>0\), and the equivalence uses transport
along \(tm=n\); \(t\) need not be the orbit period.

`SigmaOrbitSegmentSupportStatement` says that for each supplied
supercuspidal support of the lifted \(P\), there is a segment of degree
\(m\) whose head is the lifted \(Q\) and whose start belongs to that support.
The base-field, extension-field and carrier universes are independent.
The lifts use the maximum of the extension-field and carrier universes.

Henniart–Lemaire, *Changement de base et induction automorphe pour
GL_n en caractéristique non nulle* (2011), II.4.12, proofs of the Proposition
and Corollary (printed p. 96), use the segment and orbit parameters together.
The proof here classifies the lifted seed as a segment head and computes its
support from the quotient of the increasing segment induction, using
Zelevinsky, *Induced representations of reductive p-adic groups II* (1980),
§§9.1 and 9.3 (printed pp. 197–198). Square-integrability gives unitarizability,
so the normalized orbit-product support inclusion applies. Support uniqueness,
Zelevinsky §1.10 (printed p. 174), identifies the resulting multiset with the
supplied support. The segment start is its member at index zero.
