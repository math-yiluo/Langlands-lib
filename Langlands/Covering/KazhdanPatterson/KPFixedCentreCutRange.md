# The trace of a cutoff test on the central character space

This module derives a spectral counterpart to central averaging in the simple trace formula of Flicker–Kazhdan, *Metaplectic correspondence* (1986), §18. It uses `KPFixedCentreCutAction` and the trace compression theorem `compression_trace_of_range` from `Langlands.Analysis.HilbertSumTraceProof`.

Let $R$ be a representation on a complex Hilbert space by bounded operators with continuous orbit maps. Assume the group is second countable, locally compact and Hausdorff. Write $Z$ for its centre and assume that $\Gamma\cap Z$ is discrete and acts trivially. For a `KPTraceCentralTest` with character $\omega$ and cutoff $w$, define

$$
\operatorname{cutVector}(y) = \int_Z w(z)\omega(z) R(z^{-1}) y\,d\mu(z).
$$

`cutVector_mem` proves that this vector has central character $\omega$. After pairing against an arbitrary vector, cutoff independence applies to the continuous lattice-invariant integrand without the weight. The cutoff can therefore be translated by any central element. Translating the integration variable gives the character law.

`integral_eq_cutVector` factors the action of the cutoff test as the action of the original compact test followed by `cutVector`. The proof uses Fubini with compact support, a left translation in the group variable and boundedness of each representation operator.

Suppose a trace-class operator $T$ acts by integration against the cutoff test. `trace_cut` gives a trace-class operator on the closed central character space with trace equal to the trace of $T$. Indeed the range of $T$ lies there, so compression preserves its trace. On that space the orbit map is a central eigenfunction. Thus the compressed operator acts by integration against the original test multiplied by $\int_Z w\,d\mu$, the central quotient volume computed in `KPFixedCentreCutAction`.
