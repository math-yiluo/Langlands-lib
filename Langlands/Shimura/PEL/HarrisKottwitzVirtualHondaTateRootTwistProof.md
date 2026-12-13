# Taking roots and constructing the twisting matrix

`virtualRootTwist` proves `VirtualRootTwistStatement`. Choose an \(s\)-th
root \(\alpha\) of \(\pi\), which is nonzero since \(z^s=\pi t\ne0\).
Then \(\beta=z/\alpha\) has \(s\)-th power \(t\). Integrality descends
from positive powers. Restrict each embedding of \(\mathbf Q(\alpha)\)
to \(\mathbf Q(\alpha^s)\). The Weil identity there determines the
\(s\)-th power of the norm of the image of \(\alpha\), and injectivity
on nonnegative reals gives weight one for \(p^r\).

For the common denominator \(d\), both \(d\beta\) and \(d/\beta\) are
integral since their \(s\)-th powers are \(d^{s-1}\) times \(dt\) and
\(d/t\). The subring they generate over \(\mathbf Z\) in \(\mathbf C\)
is finite and torsion free, hence free as a module over \(\mathbf Z\).
In an integral basis take the matrices of multiplication by the two
generators. Their products in both orders are \(d^2 I\). Over
\(\mathbf Z_{(p)}\), scaling each by the inverse of \(d\) gives mutually
inverse matrices. The row of basis elements in \(\mathbf C\) is nonzero
because it spans the unit over \(\mathbf Z\). Expanding the products of
\(d\beta\) with the basis elements and cancelling \(d\) proves the row
eigenvector identity for the first scaled matrix.
