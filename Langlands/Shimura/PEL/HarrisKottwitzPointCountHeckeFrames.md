# Common frame levels for tame Hecke transport

For levels \(U_1,U_2\) and a transporter \(g\), the Hecke intersection is
\(W=U_1\cap gU_2g^{-1}\). If \(V_i\) is a normal compact open subgroup of
\(U_i\), the common finer level \(N=V_1\cap gV_2g^{-1}\) is normal in \(W\).
In \(W\) this subgroup is the intersection of the preimages of \(V_1\) and
\(V_2\) along the inclusion and \(k\mapsto g^{-1}kg\), respectively.
`heckeLeftQuotientHom` and `heckeRightQuotientHom` are the induced maps
from \(W/N\) to \(U_i/V_i\).

The forgetting and transporter arrows on these two levels commute with
level inclusion. They also intertwine the inverse right translations by
representatives of corresponding quotient classes. The transporter
square follows from \(k^{-1}g=g(g^{-1}kg)^{-1}\).

In the Harris tower, `cmHarrisPointCountHeckeFrameLevel` specializes this
construction to a single base level and its congruence kernel modulo the
\((r+1)\)-st power of the chosen coefficient maximal ideal. This is the
common refinement for the two frames in the tame Hecke coefficient
transport. The tame transporter \(g\) belongs to the opposite group, and
its ordinary-group transporter is \((g.\mathrm{unop})^{-1}\).

The intersection and the two legs are those of Kottwitz, *Points on
some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
(1992), §6, pp. 392–393. The trace application uses the correspondences
in Kottwitz, *On the \(\lambda\)-adic representations associated to some
simple Shimura varieties*, Invent. Math. 108 (1992), §5, pp. 661–663.
