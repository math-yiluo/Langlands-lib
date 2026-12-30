# The dual of a quasi-split z-extension

`Langlands.Endoscopy.Global.Realization.ZDualStatement` formulates the
dual-group input to Kottwitz and Shelstad, *Foundations of twisted endoscopy*
(Astérisque 255, 1999), §2.2, p. 21, immediately before and in Lemma 2.2.A.
The dual exact sequence, the restriction of the action and the natural
projection there motivate this formulation. The matrix coordinates and
topological conditions below make the identifications precise in the
Library's model. The statement stops before the lifting argument in the lemma.

Let \(F\) be a number field and \(S\) a global setting with \(T_1\) Weil-type
group \(W\). Fix a datum \(D\), a realization \(R\) of its endoscopic group
\(H\), and a z-extension \(Z\to H_1\to H\) with \(H_1\) quasi-split.
The statement asks for a Galois matrix L-group with a dual model \(M\) of
\(H_1\) and a continuous section preserving a splitting in the sense of
`IsSplittingSection`. Its pullback gives the section of a
`ZPair.DualRealization` over \(W\).

The latter structure embeds the kernel of the datum over \(W\) as a closed
subgroup of the pulled-back L-group over the identity. Together with the new
dual centre it generates the full dual group of \(H_1\). The two centre maps
are closed embeddings onto the respective centres, compatible under the
dual of the map on algebraic fundamental groups. The new centre has the
Galois action specified by `ZPair.RespectsGalois`. The `CentralDualProjection`
is the dual-torus component of the projection to the L-group of \(Z\).
It is a continuous cocycle with the prescribed restriction on maximal tori
and is trivial on both the chosen section and the included dual group of \(H\).

Three conditions identify these maps with the original matrix data.

* For some pair of maximal tori related by a map over \(H_1\to H\), the
  inclusion acts by precomposition with the induced cocharacter map over
  \(\overline F\). The membership proof at the source makes this an equality
  about elements of the datum. `R.dual_eq` identifies that matrix kernel
  with the one used by `R.dualModel`.
* The old centre map sends a character of \(\pi_1(H)\) to its pullback along
  the cocharacter quotient at `chosenChoice`, followed by the torus
  embedding of `R.dualModel`.
* For each \(w\in W\) there is a lift in the datum whose conjugation on the
  kernel intertwines with conjugation by the new section at \(w\). There is
  no assertion that these lifts form a continuous section or that their
  subgroup projects by a quotient map.

## Why separation is necessary

`Setting` assumes a topological group with a continuous dense projection to
the absolute Galois group. These conditions permit a nontrivial indiscrete
factor in the kernel of the projection. For example one can take a product
with such a factor, project away the factor, and lift the local maps with
constant identity in that coordinate. The usual Hausdorff Weil group
satisfies the added \(T_1\) hypothesis.

`t1Space_of_dualRealization` proves necessity even for an arbitrary target
matrix L-group over \(W\). For fixed \(w\), the continuous map
\(v\mapsto d.s(vw^{-1})\) pulls the closed range of \(d.i\) back to
\(\{w\}\). At \(w\) its value is the included identity. Conversely, applying
the Weil projection to an equality with an included element gives
\(vw^{-1}=1\). Thus every singleton is closed.
