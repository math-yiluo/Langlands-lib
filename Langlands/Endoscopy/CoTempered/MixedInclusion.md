# Choosing the inclusion in the signed extension

The induction step of AGIKMS, Proposition 4.5.2 (printed pp. 94–95), compares
the action on a submodule with the action obtained by inducing a smaller
inclusion. The following argument identifies maps on the actual representations.

In a nonsplit extension $0\to U\xrightarrow{j}V\xrightarrow{q}W\to0$ with
irreducible ends, let $i:L\to V$ be injective with $L$ isomorphic to $U$.
`Extension.identify` gives an isomorphism $\iota:U\to L$ with $j=i\iota$.

* `liftKernel` uses the inverse of $j$ on its range to factor any intertwiner
  killed by $q$ through $j$. Equivariance follows by injectivity of $j$.
* A section $s$ of $q$ would give a retraction of $j$ by factoring $1-sq$
  through $j$. This proves `no_section`.
* For any isomorphism $f:U\to L$, the composite $qif$ is zero since otherwise
  it is invertible and gives a section. Thus $if=jc$ for an injective
  endomorphism $c$ of $U$. Irreducibility makes $c$ invertible, so one can
  take $\iota=fc^{-1}$.

`Sequence.signedWithInclusion` applies this to `Sequence.signedDual`.
The comparison at the subrepresentation identifies $U$ with the ordinary
terminal quotient. A second ordinary model $L$ of the same quotient and an
embedding $i$ are supplied. The extension and its signed action stay fixed
while the choice of isomorphism makes the inclusion equal to $i\iota$.
