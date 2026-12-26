# A single torus translation contracting split nilpotents

`splitNilContraction` proves `SplitNilContractionStatement`. It combines
the integral coordinates of `splitNilWeights` with one diagonal element
of the split torus of the `SplitBC` model.

## The lattice criterion

Write \(s_i\) for the scaling factor `scale b n F i` of the \(i\)-th axis
of the model lattice \(\Lambda\), and \(\mathcal O_F\) for the integer
ring of the valuation. The public lemma `mem_lieModel_iff` states that
for \(x\in\mathfrak g(F)\)
\[
 x\in L\quad\Longleftrightarrow\quad
 s_i^{-1}x_{ij}s_j\in\mathcal O_F\quad\text{for all axes }i,j.
\]
The forward direction evaluates \(x\) on the scaled basis vector
`basisVec j` of \(\Lambda\). For the converse, each scaled coordinate
\(s_i^{-1}(xv)_i\) of \(xv\) is the sum over \(j\) of
\(s_i^{-1}x_{ij}s_j\) times the integral coordinate \(s_j^{-1}v_j\) of
\(v\in\Lambda\).

If \(k\in G(F)\) satisfies \(kv\in\Lambda\Leftrightarrow v\in\Lambda\)
for every \(v\), then \(\operatorname{Ad}(k)x\in L\) if and only if
\(x\in L\): one direction is the computation
\(kxk^{-1}v=k(x(k^{-1}v))\), and the other applies it to \(k^{-1}\).

## The torus element

Let \(x\in L\) be nilpotent and let \(p\in F^\times\) be integral. Take
\(k\) and the weights \(d\) from `splitNilWeights`. Since
\(d_{i^{\mathrm{rev}}}=-d_i\), the diagonal matrix \(t\) with entries
\(p^{d_i}\) is the point of the split torus given by `diagonal` at the
parameters \(p^{d_{\mathrm{row}(j)}}\); on a middle axis the weight is
zero and the entry is one. Conjugation by \(t\) multiplies the
\(ij\)-entry by \(p^{d_i-d_j}\). Put \(g=k^{-1}tk\).

Conjugation by \(k\) takes \(p^{-1}\operatorname{Ad}(g)x\) to
\(p^{-1}\operatorname{Ad}(t)\operatorname{Ad}(k)x\). Its \(ij\)-entry is
\(p^{d_i-d_j-1}(\operatorname{Ad}(k)x)_{ij}\). Where this entry is
nonzero, \(d_i\ge d_j+2\), so the exponent is nonnegative and the power
of \(p\) is integral. Since \(\operatorname{Ad}(k)x\in L\), the
criterion gives \(p^{-1}\operatorname{Ad}(g)x\in L\).

## Tangent directions modulo the lattice

Let \(r\in L\) and put
\(w=\operatorname{Ad}(t^{-1})\operatorname{Ad}(k)r\), whose
\(ij\)-entry is \(p^{d_j-d_i}(\operatorname{Ad}(k)r)_{ij}\). Let \(z\)
keep the entries of \(w\) with \(d_i>d_j\) and replace the others by
zero. The skew equation pairs the entries \(ij\) and
\(j^{\mathrm{rev}}i^{\mathrm{rev}}\), which have the same weight
difference, so \(z\) is again skew. Every entry of \(z-w\) is zero or
\(-p^{d_j-d_i}(\operatorname{Ad}(k)r)_{ij}\) with \(d_j\ge d_i\), so the
criterion gives \(z-w\in L\).

Put \(u=\operatorname{Ad}(k^{-1})z\). Since
\(\operatorname{Ad}(g^{-1})r=\operatorname{Ad}(k^{-1})w\), conjugating
by \(k\) takes \(u-\operatorname{Ad}(g^{-1})r\) to \(z-w\), so
\(u-\operatorname{Ad}(g^{-1})r\in L\). The entries of
\(\operatorname{Ad}(k)u=z\) vanish unless \(d_j<d_i\), and the last
clause of `splitNilWeights` gives \(y\in\mathfrak g(F)\) with
\(u=yx-xy\).
