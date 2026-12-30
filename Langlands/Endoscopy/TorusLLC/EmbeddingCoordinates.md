# Coordinates of a Weil restriction under a change of field

For a finite extension $K/F$, write $T_K=\operatorname{Res}_{K/F}\mathbb G_m$.
The subscript here specifies the field from which scalars are restricted.
`extensionPointsEquiv` reads a rational point as a unit of $K$ using
$K\otimes_F F\cong K$. In characteristic zero, for any embedding
$j:K\hookrightarrow\overline F$, `embeddingCocharacter j` is the indicator
of $j$ in the splitting of $T_K$ indexed by the embeddings of $K$. These
are the constructions of `inducedPointsEquiv` and `identityCocharacter`
with the source allowed to be an abstract field and the embedding made
explicit.

For an $F$-isomorphism $e:K\simeq L$, `WeilGm.commCongrIso` gives
$f:T_K\simeq T_L$. The two coordinate formulas are

* `extensionPointsEquiv_congr` identifies $f$ on rational points with
  $e:K^\times\to L^\times$. The proof compares affine coordinates with
  global sections, where the map on units comes from $e\otimes 1$. The
  right unit isomorphism commutes with this map by tensor induction.
* `embeddingCocharacter_congr` gives $f_*(\nu_{j\circ e})=\nu_j$ for
  $j:L\hookrightarrow\overline F$. On every test scheme, applying the
  coordinate of an embedding $\tau$ after $e\otimes 1$ gives the coordinate
  of $\tau\circ e$. This follows on pure tensors and then by additivity.
  The formula for the powers in `embeddingCocharacterEquiv_symm_points`
  therefore reduces the equality to $\tau\circ e=j\circ e$ if and only
  if $\tau=j$, by surjectivity of $e$.
