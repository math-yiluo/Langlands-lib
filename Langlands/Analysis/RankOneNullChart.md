# The positive null coordinate chart

On the subset \(u>0\), use \(q=uv+y^2\) as a coordinate of the split
root triple. `rankOneNullChart` sends \((u,q,y)\) to
\((u,(q-y^2)/u,y)\), and its inverse recovers \(q\) from \(u,v,y\).
Both maps are smooth wherever the chart is defined.

`fderiv_rankOneNullChart_apply` differentiates the quotient in the
second coordinate and leaves the other two coordinates unchanged.
In the coordinate basis the first and third rows of the differential
are those of the identity. Its determinant is \(1/u\), which is the
Jacobian used for integration over \(u,y\) at fixed \(q\).
