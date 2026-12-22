# The sign lines on the nonidentity Weil component

Let $N=s.\mathrm{NO}$, let $r=\lfloor N/2\rfloor$, and write $p$ for the number of orthogonal planes. `Shape.lineTrace` sums the signs of the one-dimensional rows. Each such sign is the value of the row at every element in the component of $j$. The plane matrices from `ProductRealPlane` are antidiagonal there. Summing the traces of the row representatives therefore gives the line sum for the whole discrete parameter (`Discrete.trace_odd`).

The number of lines is $N-2p$ by `Cartan.count`. The discreteness hypotheses give at most two lines. Indeed their weights are zero, so distinct rows have distinct signs by `realSum_nodup_iff`. This gives two cases.

* For even $N$ there are zero lines or there are two with opposite signs. Thus the sum vanishes.
* For odd $N$ there is one line, and $p=r$. By `Shape.eta_lines`, the product of the row determinant signs is $(-1)^p$ times the product of the line signs. Thus the single sign is $s.\eta\,(-1)^r$.

`AngularFactors.trace_odd` uses `AngularFactors.project` from `ProductRealWeilTrace`. Multiplication by $-1$ preserves the component, so both evaluations in the average give the same line sum. In odd dimension the embedding multiplies the orthogonal trace by $s.\eta$ on this component, removing the corresponding factor in the line sum. The resulting orthogonal trace is zero for even $N$ and $(-1)^r$ for odd $N$, agreeing with the middle line in `TorusCocycle.lift_trace_odd`.
