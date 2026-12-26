# Counting stable classes in a reverse fibre

`ReverseCountsStatement` computes the finite average used on the source
side of `CartanDisintegrationStatement`. It is an algebraic step in the
Lie algebra Fourier comparison for AGIKMS, *Local Intertwining Relations
and Co-tempered A-packets of Classical Groups*, Appendix D.3, pp. 184–185.

Take affine group schemes \(G,H\) over a field, an extension \(K\),
ordinary data \(D\) and a point \(x\) of the rational Lie algebra of \(G\).
Let \(R\) consist of rational orbit representatives in the reverse image
of \(x\) and rational orbit representatives in each of their stable classes.
Here a stable class consists of the rational points in an orbit under
\(H(K)\).

Suppose a finite list \((y_j)\) in the reverse image represents each
stable class meeting the image exactly once. On the entire stable class
of each \(y_j\), suppose both \(w\mapsto\Delta(w,x)\) and a complex
function \(b\) are constant. Then
\[
 \operatorname{reverseWeight}(R,b)=\sum_j\Delta(y_j,x)b(y_j).
\]
On the left each rational representative contributes its weighted value
divided by the number of rational classes in its stable class. The
identity includes an empty reverse image.
