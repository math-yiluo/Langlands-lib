# Extension of the unramified chart to the p-adic algebraic closure

`Langlands.Shimura.KottwitzLocal.geometricChartExistence` proves
`GeometricChartExistenceStatement`. For an unramified chart `c` and an embedding
`θ : ℂ →+* PadicAlgCl p`, it constructs a `GeometricChart c θ`.

Each \(\mathbf Q_p\)-algebra embedding \(f:\!K_w\to\overline{\mathbf Q}_p\) of a
completion at \(w\mid p\) is a closed topological embedding by finite
dimensionality over the complete base field. The condition \(v(x)<1\) is
equivalent to convergence of \(x^m\) to zero. Since \(f\) preserves and reflects
this convergence, it preserves and reflects the strict valuation inequality.
Applying the inequality to inverses of nonzero elements gives the criterion for
membership in the completed integers.

Restricting \(f\) to \(K\) and using `thetaEmbeddingEquiv` gives a complex
embedding \(i\). Testing the strict inequality on global integers identifies
\(w\) with `harrisPlace p θ i`. Two local embeddings with the same label
therefore lie over the same place and agree on the dense image of \(K\).
The completed tensor comparison identifies
\(\mathbf Q_p\otimes_{\mathbf Q} K\) with \(\prod_{w\mid p}K_w\), so
\(\sum_{w\mid p}[K_w:\mathbf Q_p]=[K:\mathbf Q]\). Each local degree counts
embeddings into \(\overline{\mathbf Q}_p\) by separability. The injective label
map is thus bijective, and its inverse gives the required place embeddings.

The proof applies `extensionChart` over \(\overline{\mathbf Q}_p\) and splits
each coefficient algebra \(K_w\otimes_{\mathbf Q_p}\overline{\mathbf Q}_p\)
by `embeddingEvaluationStatement`. Applying the splitting to matrix entries
and reindexing along the label bijection gives the coordinate isomorphism.
The formula `extensionChart_tmul` on \(z\otimes 1\) proves scalar compatibility.
The formula `extensionChart_baseChange` sends an entry \(x\) of the original
chart to \(x\otimes 1\), which evaluates to \(f(x)\) in the corresponding
geometric factor. This supplies the chart extension identity.

The completed tensor decomposition used in the proof is the finite-place
decomposition of Serre, *Local Fields* (1979), Ch. II, §3, Theorem 1,
printed pp. 30–31.
