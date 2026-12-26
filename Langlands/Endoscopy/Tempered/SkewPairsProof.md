# Extracting alternating planes by rank-nullity

`Langlands.Endoscopy.Tempered.skewPairs` proves `SkewPairsStatement`.
Write $B(x,y)=x^t A y$. Skew symmetry and characteristic zero give
$B(x,x)=0$.

Suppose $k$ standard pairs have been constructed. Let $T$ send a vector
to its pairings against these $2k$ vectors. Each coordinate vector is
the image of one of the chosen vectors or its negative. Thus $T$ maps
their span onto the entire coordinate space. This span together with
$\ker T$ generates the full space, and $\ker T$ has codimension $2k$.

If $B$ vanished on $\ker T\times\ker T$, every vector in $\ker T$ would
pair to zero against the full space by the preceding decomposition. Then
$\ker T\subseteq\ker A$ would give $\operatorname{rank} A\le 2k$.
When $k<m$, choose two vectors of $\ker T$ with nonzero pairing and
rescale the second to make their pairing one. This extends the list.

After $m$ steps $\ker T$ has dimension two. Append a basis of it and use
the given bijection to arrange the columns of $g$. The spanning property
gives invertibility, and the pairings of the columns are precisely the
entries of $g^t A g$.
