# Frobenius rotation of crystalline coordinates

For a triple with matching norm, `VirtualDatum.PairedFrame.rotate` replaces
$\eta$ by $\eta\circ\Phi$, where $\Phi$ applies Frobenius on the coefficients
and then multiplies on the right by $\delta^{-1}$. This changes the scalar
embedding $i$ to $i\circ\sigma_J$. The new scale is the old scale divided by
$i(\nu(\delta))$. Indeed `KottwitzTriple.hodge_law` gives

$$
\nu(\delta) H(\Phi x,\Phi y)=\sigma_J(H(x,y)).
$$

The action of $A$ commutes with $\Phi$ and so does $\Phi^r$. Bijectivity of
$\Phi$ preserves both injectivity and spanning of the frame.

`PairedFrame.exists_embedding` shows that a frame exists with any specified
embedding extending the given map on $\mathbf Q_p$. The $r$ powers of
$\sigma_J$ give $r$ distinct embeddings by composition with the original
one, exhausting the degree bound on their number. Iterating `rotate` thus
allows two frames for the same triple to be compared over the same field.
