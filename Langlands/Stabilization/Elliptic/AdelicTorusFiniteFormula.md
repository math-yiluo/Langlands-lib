# The finite local pairing for a prescribed fundamental cocycle

Let \(T\) be a torus over a nonarchimedean local field \(L\), with finite
Galois splitting field \(P\) inside a separable closure \(M\). Put
\(G=\operatorname{Gal}(P/L)\). Fix a two-cocycle \(a\) of \(G\) in \(P^\times\)
whose class has finite invariant \(1/[P:L]\) modulo \(\mathbb Z\).

`intrinsicProduct` evaluates a finite family of cocharacters and units
after extending both to \(M\), and multiplies the resulting points.
`intrinsicFormula` uses the family in `Tate.normZeroCochain`. At
\(s\in\operatorname{Gal}(M/L)\), with \(k=s|_P\), its value for a
cocharacter \(x\) over \(P\) is
\[
  \prod_{\ell\in G} ((k\ell)x)(a(k,\ell)).
\]
Here both the cocharacter and its argument are viewed over \(M\).

Suppose `HasTorusValue` gives value \(v\) for a fixed dual element
\(\kappa\) and a local class \(y\). Then `finite_norm` gives a cocharacter
\(x\) over \(P\) of norm zero with \(\kappa(x_M)=v\), and a locally
constant cocycle representing \(y\) equal pointwise to the displayed formula.

The proof uses `localTateClass` and `finiteTensor` for the prescribed
class of \(a\). It pulls \(y\) back through `torusSplitting` and the tensor
isomorphism, then lifts the resulting torsion coinvariant to \(x\).
The tensor class formula gives the norm condition and the cocycle
`normZeroCochain`. Pulling \(\kappa\) back along extension of cocharacters
gives a fixed character by surjectivity of Galois restriction.
`exponentialCup` now realizes \(\kappa(x_M)\) as a `HasTorusValue` for the
same arguments. Uniqueness in `torusDuality` identifies it with \(v\).
Finally, evaluation sends a sum of pure tensors to a product of points.
Naturality of cocharacter evaluation and `cocharacterValue_towerExtension`
identify its inflation with `intrinsicFormula`.
