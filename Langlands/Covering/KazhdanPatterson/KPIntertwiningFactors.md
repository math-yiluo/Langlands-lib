# Local factors in the normalization of the standard intertwiner

Let \(F\) be a nonarchimedean local field, \(\pi\) a uniformizer, and \(q\)
the cardinality of its residue field. For a character \(\chi\) of
\(F^\times\), `kpInverseTateFactor` is the reciprocal Euler factor
\[
 E(\chi)=\begin{cases}
     1-\chi(\pi) & \chi|_{\mathcal O_F^\times}=1,\\
     1 & \text{otherwise}.
 \end{cases}
\]
The Lean formula accepts each field unit as the evaluation point and
expresses unramifiedness by the actual integral unit subgroup. If
\(|\chi(\pi)|_{\mathbb C}<1\), `kpInverseTateFactor_ne_zero_of_norm_lt_one`
proves that this factor is nonzero. The inverse-factor expression itself
has the value zero when the unramified Euler denominator vanishes.

For continuous \(\chi\) let \(f(\chi)\) be its multiplicative conductor
exponent. The construction uses `LocalFieldData.ofInstances` and its
actual principal-unit filtration through `multiplicativeConductor`.
`kpIntertwiningConductorScale` gives the real scalar
\[
          |n|_F^{-1/2}\,q^{f(\chi)/2}\,m^{-1}
\]
when \(n\) is nonzero in \(F\) and \(m>0\). Here \(m\) denotes the additive
Haar mass of \(\mathcal O_F\) in the source normalization. The Lean
definition takes a natural number \(n\) and a real number \(m\), and uses
the inverse of the positive square root of the normalized absolute value
of \(n\), together with the square root of the integer power of \(q\).

Given a permutation \(w\) and a family of root characters \(\chi_\alpha\),
`kpIntertwiningRegularizingFactor` is the product of \(E(\chi_\alpha)\) over
positive roots inverted by \(w\), using `permutationInversions`.
`kpIntertwiningNormalizingDenominator` gives the same product for the
characters \(|\cdot|_F\chi_\alpha\). For a covered-torus central character,
the application uses \(\chi_\alpha=\omega_\alpha^n\) from
`kpRootPowerCharacter`. The two products encode the reciprocal Euler
factors in the numerator and denominator of the formula on p. 67.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984). See §I.2, p. 62 (PDF p. 29), for the character Euler factor,
Propositions I.2.3(b) and I.2.4, p. 63 (PDF p. 30), for the products of
these factors, and p. 67 (PDF p. 34) for the conductor and Haar scale
of the normalized operator. [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
