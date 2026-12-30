# Comparison for a fixed pair of functions at all central translates

`compareSums` sends a family of finite sums of pure genuine tests to the
auxiliary presentation by `comparePair` on each summand. It preserves the
index of the family and the finite test. The multiplicative characters
\(\rho_i\) on the extension units must give smooth complex functions
(`hρ`). `descend_compareSums` follows by composing the two maps on the
indices of the finite sums and using `descendPair_compare`.

## Uniform decompositions

`LiftedConorms.iff_compareSums` concerns fixed functions \(f,g\), a source
family \(P\) and a genuine family \(T\) indexed by the positive twisted
centre. The real places of the number field are selected by an embedding
\(r\) of a finite set \(I\). At each selected place \(d\) is nonsquare.
Use real unit parameters \(a,t\), Haar measures on the real special linear
groups with their Borel structures, measures on the tori and signed
Jordan orbit measures \(A\) at the finite family of central tuples \(z_j\).
Each coordinate of \(z_j\) has zero imaginary part.

The regular lifts \(\sigma,\sigma'\) project to the real parts of the same
rational rows. The central lifts \(\kappa,\kappa'\) project respectively to
\(z_{\pi(k)}\) and \(z_{\pi'(k')}\). The two maps from finite index sets
must have equal images in \(J\). Multiplicities may differ. Each
presentation has its own complex unit factors \(Q,Q'\) on the regular rows.

Under these hypotheses `LiftedConorms` for \(P,T\) is equivalent to
`LiftedConorms` for \(P,\operatorname{compareSums}(T)\). Descend each
expansion by `LiftedConorms.iff_torusConorms`, identify the descended
families and use `torusConorms_iff_of_range_eq`. The coefficients may
change in this argument. For each linked pair and each choice of orbital
data they must work simultaneously for all translates.

## From orbital identities to matching

`matchesTranslates_of_comparedRows` assumes one of those two uniform
decompositions, an open window \(W\), nonempty \(I\), and \(d\) nonsquare
in the number field. For each translate it suffices to verify either the
genuine regular orbital identity for \(P,T\) or the auxiliary one for
\(P,\operatorname{compareSums}(T)\). These identities use the following
additional data.

* The representatives \(u_i\) lie outside the norm subgroups (`hu`).
  The regular orbit measures \(\nu\) satisfy `CompatibleOrbits` with the
  given group and torus measures at every regular point (`hν`).
* The roots of the pairs chosen by \(\alpha,\beta\) project to the real
  samples (`hα`, `hβ`). The row factors \(M,N\) are arbitrary complex
  units, independent of \(Q,Q'\).
* The characters \(\chi_i\) restrict on scalar units to the norm sign
  (`hχ`). For every extension unit \(x\), the root parameter of
  \(\chi_i\) at \(x\) times \(\theta_i\) on its Hilbert image is one
  (`hθ`). The auxiliary formula also uses real units \(s_i\).

`orbitalAgreement_compare` reduces either identity to the genuine one.
`liftedAgreement_of_genuineRows` descends it and lifts it again at the
prescribed \(\sigma\). `LiftedConorms.matchesTranslates` then gives
matching for the same \(f,g\) at every corresponding positive central
translate, including the singular conorm conditions.
`averagedMatching_of_comparedRows` applies `OrbitalAverage.averaged` with
its inputs, connected reductivity, quasi-semisimplicity, split regularity,
elliptic measures and test function hypotheses.

This is an internal application of the real product comparison and
conorm results. The expansion of the actual orbital integrals and the
regular identities are hypotheses. The result does not construct an
adelic transfer from the real factors.
