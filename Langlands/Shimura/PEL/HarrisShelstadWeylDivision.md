# Smooth division at the collision walls of an elliptic Harris Cartan

At a diagonal elliptic semisimple point, use real angles \(x_{\tau i}\)
to replace each diagonal entry \(d_{\tau i}\) by
\(d_{\tau i}\exp(i x_{\tau i})\). Every diagonal sequence tending to that
point at fixed multiplier lifts to angles tending to zero. The lift takes
the argument of the ratio of each diagonal entry to the corresponding
limiting entry.

The linear collision product \(P_d(x)\) has a factor
\(i(x_{\tau j}-x_{\tau i})\) for each pair \(i<j\) with
\(d_{\tau i}=d_{\tau j}\). This uses the positive roots of the diagonal
centralizer. The linear forms have distinct kernels, and the product is
nonzero at angular parameters for which the corresponding point is regular.

`HarrisShelstadWeylNumeratorStatement` expresses the analytic input in
these coordinates. It requires a smooth function \(N\) agreeing with the
product of \(P_d\) and the volume-weighted stable orbital integral near
the origin on regular points. The function vanishes on the collision
walls. Its derivative in the direction \(v_{\tau i}=i\), of order the
number \(m\) of collision factors, has the prescribed singular value
times \(m!P_d(v)\). Here the value of \(v_{\tau i}\) is the coordinate
index viewed as a real number.

`harrisShelstadEllipticLimit_of_weylNumerator` proves that this input
implies the diagonal Harris limit. Smooth division gives
\(N(x)=P_d(x)U(x)\) with \(U\) smooth. Along the line \(tv\), Leibniz's
rule gives the derivative of order \(m\) as \(m!P_d(v)U(0)\).
The coefficient is nonzero, so the stipulated derivative identifies
\(U(0)\). Continuity of \(U\) gives the limit along every lifted sequence.

This is the calculus step in the approach using Shelstad's smooth
stable orbital function and the singular derivative formula. It uses
the linear factors at the selected semisimple point and takes the
smooth numerator and its derivative identification as hypotheses.
[Shelstad, §2.9](https://sites.rutgers.edu/diana-shelstad/wp-content/uploads/sites/189/2019/11/shelstadorbintegendoslindist.pdf)
