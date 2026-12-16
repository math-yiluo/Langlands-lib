# Lowering the discrete weight of a centered segment

Let $d$ be a parameter for a real unitary discrete series block of rank
two, of exponent $e$ and weight $w>0$. Fix centered segment quotients $J$
and $X$ of the same length $r=k+1$ on blocks with parameters $(e,w)$ and
$(e,w+1)$ respectively. Put $N=2r$. `realDualExteriorTranslation` gives a
`RealSegmentCentralProjection` onto a copy of $J$ in the tensor product of
$X$ with `shiftedWedgePair N r (1/2)`, the dual exterior power with trace
shift $1/2$. The character is specified by `centeredPairParameter N k d`.
Its two strings start at $e+k/2+w/2$ and $e+k/2-w/2$ and decrease by one.

The proof proceeds by induction on length, using the two endpoint cuts
of `realDualExteriorFusion`. In length one the character specializes to
`Singleton.discretePair d`, so `Singleton.realDualExteriorStep` applies.
The same result for the two inducing blocks themselves combines with
`realDualExteriorSingleton` to give the singleton input to fusion. Indeed
the raised weight is at least two and the trace shift gives the upper
endpoints $e+w/2+1$ and $e-w/2$.

In length two the singleton input serves on both sides of the cut. In
greater length, `realSegmentQuotientExistence` supplies shorter centered
quotients for the two weights. Apply the induction hypothesis to these
quotients and `realDualExteriorSegment` to the raised one for its support
bound. Fusion then gives the projection for the given full quotients.
