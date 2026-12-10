# Centered cyclic Steinberg products

Let \(F\) be a finite extension of \(\mathbb Q_p\) with residue field of
cardinality \(q\), and let \(n,r>0\). Choose a uniformizer \(\varpi\) of
order one. Let \(\kappa\) be an unramified circle-valued character such that
\(\kappa(\varpi)\) is a primitive \(r\)-th root of unity. The centered cyclic
product in rank \(rn\) is the normalized induction of the \(r\) successive
\(\kappa\circ\det\) twists of the rank-\(n\) Steinberg representation. This is
the single-block representation of Waldspurger, §III.3.

`centeredCyclicSteinbergProperties` identifies the centered product in
successor ranks with `CyclicSteinbergColumnTrace.inducedSteinberg`. Each
Steinberg factor is irreducible and square-integrable modulo the center, and
the determinant twist has modulus one. The unitary twist lemma preserves
square-integrability, and square-integrability supplies unitarizability.
`squareIntegrableBlockInductionIrreducibility` applies to the induced
product of these factors. The representation equivalences for normalized
product induction transfer irreducibility to `inducedSteinberg`.
The theorem takes an additive Haar measure on \(F\) giving its integer ring
\(\mathcal O_F\) volume one. The proof chooses Haar measure on
\(\mathrm{GL}_{rn}(F)\) giving \(\mathrm{GL}_{rn}(\mathcal O_F)\) volume
one. With these measures and the actual residue cardinality \(q\),
`centered_twisted_rotation_trace_all` supplies admissibility and a nonzero
intertwining operator from the determinant twist to the original
representation.

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires* (1991), §§III.3 and V.11.
[Canadian Journal of Mathematics](https://doi.org/10.4153/CJM-1991-049-5)
