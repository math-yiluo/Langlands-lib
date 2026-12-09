# The single-slope locus is clopen

The statement `CompactJacquetSingleSlopeClopenStatement` assumes `[IsNonarchimedeanLocalField F]`. The theorem `compactJacquetSingleSlopeClopen` proves that the locus of equal eigenvalue valuations in each positive-rank general linear group over \(F\) is clopen. The restriction of a Schwartz–Bruhat test to this locus is again a Schwartz–Bruhat test.

For a matrix \(g\) of rank \(n\), membership in the single-slope locus means that \(a^{-1}g^n\) has unit roots for some scalar \(a\). The determinant order identity gives \(\operatorname{ord}(a)=\operatorname{ord}(\det g)\). Replacing \(a\) by \(\det g\) rescales the characteristic polynomial roots by a valuation-one scalar. The coefficient formula for `Polynomial.scaleRoots` preserves the defining coefficient conditions of `HasUnitRoots` under this rescaling. The single-slope locus is then the preimage of `compactSlopeSet n 1 1` under the continuous map \(g\mapsto (\det g)^{-1}g^n\). Conjugation invariance follows from the fixed-scalar criterion.

This is the compact-modulo-center cutoff for the compact trace in the general linear group, as used in Clozel, *The fundamental lemma for stable base change* (1990), §2.1, pp. 258–259, and Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires* (1991), III.2, pp. 859–860.
