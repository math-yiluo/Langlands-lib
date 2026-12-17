# From the global cameral defect to weights on the curve

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.9, p. 70,
expresses the global invariant as a sum of local invariants. Corollary
4.9.4 describes it using the Weyl invariants of the Lie tensor of the
normalization quotient. `CameralWeightStatement` states the corresponding
localization of that **cameral** expression. This module neither proves the
statement nor identifies the invariant with a dimension of a Picard stack.

## The disc model

Let $q$ be a map from $S=\operatorname{Spec}\Omega[[t]]$ to the twisted
quotient $C$ over the curve. For an arc $a$ of the split toral quotient,
let $Z$ be the spectrum of `Local.cameralAlgebra a`, with projection $p$ to $S$.
`IsCameralDisc σ π F q a` requires two maps over the curve, a frame
$f:S\to R$ and a map $y:Z\to T$, making
$$
\begin{matrix}
 Z&\xrightarrow{y}&T\\
 \downarrow p &&\downarrow\pi\\
 S&\xrightarrow{q}&C
\end{matrix}
$$
cartesian. For each Weyl element $w$, translating $y$ by the section
`F.coord w` pulled back along $f p$ must agree with precomposition by
the spectrum of `Local.cameralAction a w⁻¹`. The inverse converts the
left action on functions to the geometric left action.

## Sum and comparison

The curve is smooth of relative dimension one, proper and geometrically
connected over a finite field. The reduced root datum has finite root
index set and finite free lattices. We assume `GoodCharacteristic` for a
base, a finite group acting on the datum, an étale right torsor under it,
the toral twist, dilation and Weyl data, and a finite étale scheme $R$
representing the torsor via a section $s$. The deck transformations act
on $s$ by inverse right translation and the Weyl coordinates agree with
the chart at $s$. The twisting line bundle admits a square root and has
degree greater than twice the genus. Its twisted quotient has a locally
finite type scheme of sections. The action $σ$ leaves the twisted cover
invariant and agrees with the Weyl action in every line frame.

For the generically regular open $U$ of this scheme of sections, the
statement asks for a single `GeometricWeight X U`. For each algebraically
closed field $\Omega$ and parameter $b$ over it, the points $x$ of the
corresponding geometric curve with positive weight form a finite set $S_b$,
and
$$
  \operatorname{cameralDelta}(b)=\sum_{x\in S_b} W(\Omega,b,x).
$$
Here `cameralDelta` uses the split cameral family and `deckCharacterAction`.
The comparison ranges over formal coordinate discs defined over an
algebraically closed field $K$, extended along any $K\to\Omega$ compatible
with the base point of $b$ and taking the centre to $x$. Restricting the
section at $b$ gives $q$. The preimage of the regular open is nonempty.
For **every** disc model as above with nonzero discriminant and cameral
algebra finite over $\Omega[[t]]$, the weight at $x$ is
`Local.lieDefectDimension a`. This is the dimension of Weyl invariants
in the tensor of the normalization quotient with the split toral Lie
algebra, including when the weight is zero.

The formulation separates the choice of coordinates from the sum. The
reason for the comparison is that a quotient supported on finitely many
points decomposes into its completed local terms. A frame selects one
copy over the disc in the splitting torsor, leaving its Weyl stabilizer.
The cartesian square and equivariance specify exactly the cover and action
on this copy. Existence of the frames and arc models is separate from the
universal implication here.
