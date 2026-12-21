# Simultaneous lifts for paired filtration quotients

The evaluation spaces in AGIKMS §4.3, pp. 85–86, compare individual geometric subquotients under the twist. `PairedFlag` isolates a linear algebra consequence of such comparisons. Let \(0=F_0\subseteq\cdots\subseteq F_k=V\) be a finite filtration of a complex vector space. Write \(p_i\) for a linear map on \(V\) identifying \(F_{i+1}/F_i\) with \(W_i\). Its values outside \(F_{i+1}\) play no role. Let \(T\) be an endomorphism of \(V\), \(\sigma\) a permutation of the indices, and \(u_i:W_i\simeq W_{\sigma i}\) linear equivalences. Require
\[
 p_{\sigma i}(Tx)=u_i(p_i(x))
 \qquad\text{when }x\in F_{i+1}\text{ and }Tx\in F_{\sigma i+1}.
\]

`PairedFlag.lift` constructs a representative \(x\) of each \(w\in W_i\) satisfying both membership conditions. Induct on \(i\). Given an arbitrary lift, lower the filtration bound on \(Tx\) one step at a time. Suppose \(Tx\) lies in \(F_{a+1}\) with \(a>\sigma i\), and write \(a=\sigma j\). If \(i<j\), then \(x\in F_j\), so compatibility makes the grade \(a\) component of \(Tx\) zero. If \(j<i\), apply the induction hypothesis in grade \(j\) to the inverse image under \(u_j\) of this component. Subtracting that lift preserves the grade \(i\) class and puts the transform in \(F_a\).

Linear sections \(s_i\) exist by surjectivity on the intersection of the two steps. Their sum from the product of the \(W_i\) is surjective by induction on the original filtration. Choose a linear right inverse with components \(q_i\). In any expansion \(\sum s_i w_i\) belonging to \(F_a\), the largest nonzero index must be less than \(a\), by reduction modulo the preceding step. Applying the same argument in the order given by \(\sigma\), using the preimages under \(T\) of the filtration steps, shows that \(q_i(x)=0\) if \(Tx\in F_{\sigma i}\).

`PairedFlag.splitting` packages the sections, the resolution \(\sum s_i q_i=1\), the equality \(q_i=p_i\) on \(F_{i+1}\), and the vanishing on the transformed lower step. All arguments allow infinite-dimensional quotient spaces.
