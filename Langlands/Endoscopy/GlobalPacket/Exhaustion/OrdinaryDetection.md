# The ordinary discrete spectrum from grouped positive comparisons

`OrdinaryDetectionStatement` is a conditional Hilbert space step towards
the discrete decompositions of Arthur, *The Endoscopic Classification of
Representations*, §1.5, pp. 45–46, Theorem 1.5.2, and Mok, *Endoscopic
Classification of Representations of Quasi-Split Unitary Groups*,
arXiv:1206.0882v5, pp. 34–35, Theorem 2.5.2. It specializes
`GroupedDetectionStatement` to the canonical right action. The conclusion
identifies a closed span. The identification and multiplicity of the
representations whose images form that span are separate questions.

Let \(G\) be connected reductive over the number field \(F\), with the
affineness and local finite type hypotheses in Lean. Use the ambient
\(L^2\) for `RestrictionSplitCentre.canonicalMeasure F G`, the canonical
action, and the full adelic Haar integral \(R(f)\) of that action.
Fix Hecke data, placewise symmetries and finite-place open subgroups
\(L_p\). Take a family \(f_j\) in `AllowedTest` with the indicated smooth
structures and finite sets of places \(V_j\). The action used here is
ordinary, with no twisting operator. Relating a height-zero coefficient
to this integral requires its own normalization argument.

The following hypotheses concern the tests and the whole discrete spectrum.

* `ApproximatesLocalKernels` means that given any initial finite set \(S\),
  open identity neighbourhood \(U\), and \(\delta>0\), one can choose
  \(j\) with \(S\subseteq V_j\) and a nonnegative integrable real function
  \(g\) of integral one supported in \(U\) such that
  \(\int |f_j-g|<\delta\). Only \(g\) needs to have this small support.
  This scalar condition makes sense independently of any representation.
* Each \(R(f_j)=T_j^*T_j\) for some bounded operator on the ambient space.
* At each \(j\), retain groups \(r\) of labels \(a_{jri}=(\nu,c)\).
  Every discrete isotypic part must occur in `levelSelectedParts` for
  some \(r,i\) at every \(j\) with \(V_j\) containing a sufficiently
  large finite set depending on the part. This includes residual classes.
  Labels and group indices can vary with \(j\).

For each \(j,r,i\) let \(E_{jri}\) be `block`, the closed span of the
selected isotypic parts, and take any closed \(W_{jri}\subseteq E_{jri}\).
For each \(j,r\) assume that the traces of the compressions of \(R(f_j)\)
to \(E_{jri}\), and the traces after further compression to \(W_{jri}\),
both have unordered sum \(z_{jr}\) over \(i\). In particular a radius
and a class of outside characters can be held fixed together. No equality
between individual traces within a group is required. Trace class on
each block follows from `AllowedTest.traceClass`.

Assuming the grouped criterion, the conclusion is
\[
  \texttt{discreteSpectrum}\ F\ G\ h_G =
  \overline{\sum_{j,r,i}\iota_{E_{jri}} W_{jri}}.
\]
The sum on the right is a submodule supremum in the ambient space.
It need not be direct. The criterion requires genuine discrete trace
sums. In a spectral comparison the proper contributions must already
have been accounted for before supplying these sums.
