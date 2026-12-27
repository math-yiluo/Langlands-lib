# Local coordinates and orbital transport

`FrameOrbitTransportStatement` gives a way to compute the scalar of
`OrbitCalibrationStatement` from two instances of `OrbitTerm.FrameMass`.
It uses compatible quotient measures for a common two-sided Haar measure
$\mu$ on a locally compact second countable group $G$ acting continuously
on a Hausdorff space $Y$.

Take orbit terms $A,B$ and a continuous group automorphism $c$ with
continuous inverse preserving $\mu$. Let $E$ be an injection of $Y$ into
itself satisfying $E(j A.x)=c(j)E(A.x)$ and $E(A.x)=h^{-1}B.x$. The
coordinate space $V$ is locally compact, totally disconnected and Hausdorff,
with a chosen zero. Its measure $db$ is positive on nonempty open sets
and finite on compact sets. Suppose the stabilizer charts $e\circ C$ and
$e'\circ C'$ have frame masses $r,s$ relative to $db$, with $r\ne 0$, and
that for $v$ near zero
$$
h\,c(e(Cv))\,h^{-1}=e'(C'v).
$$
Here frame mass means that the stabilizer volume of the chart image of
each sufficiently small compact open set is the given coefficient times
its $db$-volume, as specified by `FrameMass`.

For Schwartz–Bruhat tests with $f=g\circ E$ on the orbit of $A.x$,
the unweighted orbital integrals satisfy
$$
r\,A.\mathrm{integral}(f)=s\,B.\mathrm{integral}(g).
$$
If $r=s$, the group automorphism followed by conjugation by $h$ transports
the stabilizer Haar measure exactly, giving `OrbitTransport A B c h`.
The inverse scaling comes from quotient integration with fixed ambient
measure. The assumptions allow the two charts to agree after transport
only locally at zero.
