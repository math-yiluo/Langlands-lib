# Proof of extension by separate height cutoffs

`cutoffMapExtension` proves `CutoffMapExtensionStatement` of
`WeightedReal.CutoffMapExtension`. This is the extension step in the last
paragraph of the proof of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, V.1.2, printed p. 473 (PDF p. 500).
The target $Z$ has the closed presentation $e:Z\to Q^B$ described in
`CutoffMapExtension`, with $Q$ Hausdorff.

The one analytic input is density of compact tests in almost compact
tests, `denseRange_includeCompactTest` of
`WeightedReal.CutoffExtensionProof`. The remainder of the proof is general
topology.

## The candidate extension

Choose a preserving cutoff $b_i\in D(A)$ for each $i\in B$, by the
localization hypothesis. Define

$$
F(f)_i=e\bigl(T((b_i\circ H)f)\bigr)_i\qquad(f\in D_{ac}(X)).
$$

In Lean, $F$ is the complex linear map `LinearMap.pi` of the composites
of `cutoffFamily E V H`, the projection to $b_i$, $T$, $e$ and the
projection to $i$. The almost compact topology is induced by
`cutoffFamily E V H`, so the cutoff family is continuous. With the
continuity of $T$ and $e$ this makes every coordinate of $F$ continuous,
hence $F$ continuous for the product topology. On a compact test $f$
the localization identity gives $F(f)=e(T(f))$.

## Landing in the image of $e$

The set of $f$ with $F(f)\in e(Z)$ is the preimage of the closed range
of $e$ under the continuous map $F$, hence closed. It contains the dense
image of $D(X)$, since $F(f)=e(T(f))$ there. It is therefore all of
$D_{ac}(X)$ (`isClosed_property`).

## The lift

Choose $L(f)\in Z$ with $e(L(f))=F(f)$. Linearity of $L$ follows from
linearity of $F$ and $e$ and injectivity of $e$. Since $e$ is an
inducing map and $e\circ L=F$ is continuous, $L$ is continuous. On
compact tests $e(L(f))=e(T(f))$, and injectivity gives $L\circ\iota=T$,
where $\iota$ is `includeCompactTest E V hH`.

## Uniqueness and the formula

If $L'$ is a second continuous linear extension, then $e\circ L'$ and
$e\circ L$ are continuous maps into the Hausdorff space $Q^B$ that agree
on the dense image of $D(X)$. They are therefore equal
(`DenseRange.equalizer`), and injectivity of $e$ gives $L'=L$.

For the final assertion, let $L$ be any continuous extension and let
$b$ preserve the coordinate $i$. The maps $f\mapsto e(L(f))_i$ and
$f\mapsto e(T((b\circ H)f))_i$ into the Hausdorff space $Q$ are
continuous. On a compact test both equal $e(T(f))_i$, the second by the
localization identity for $b$. Density gives equality on all of
$D_{ac}(X)$. The value is thus independent of the preserving cutoff
chosen for $i$.
