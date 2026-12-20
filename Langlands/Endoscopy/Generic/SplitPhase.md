# A split finite phase in twisted descent

`Langlands.Endoscopy.Generic.SplitPhaseStatement` gives a sufficient condition for the normalized compact tensor identity used in `TwistedIsolationStatement`. Write
\[
 A(x)=a x\theta(a)^{-1},\qquad d=\sqrt{\tau}/\sqrt{\delta}.
\]
For the ambient type `C` and the fixed-group type `c` it gives \(d>0\) and a Schwartz–Bruhat function \(v\) with
\[
 d\int_G v\,d\mu=1,\qquad P(v,c.f)=C.f\circ A.
\]

The assumptions include `IsTwistedPush` and `TwistedFibers` on the given domain, continuity of the twist, pointwise fixedness of the image of \(\iota\), a compact open subgroup \(J\), \(\iota^{-1}(J)=c.K\subset V\), and \(\mu(C.K)=\delta\mu(J)\). For \(g\in J\), ordinary conjugation by \(ag\) takes \(\iota(c.K)\) into \(C.K\) and recovers the character of `c` on pullback. The defect \(ag\theta(ag)^{-1}\) belongs to \(C.K\), and the inverse character of `C` there has value \(\chi(r)(s)\) for \((r,s)=p(g)\). Here \(p:J\twoheadrightarrow R\times S\) is a homomorphism onto a finite product and \(\chi:R\hookrightarrow\operatorname{Hom}(S,\mathbb C^\times)\) is an injective homomorphism. Finally \(\delta>0\) and \(|R|^2\delta=\tau\).

This is a derived version of the split phase calculation in Varma, *On descent and the generic packet conjecture*, Remark 5.27 and Lemma 5.28(a–c), pp. 141–143. Equations (5.13) and (5.16) motivate reduction of the inverse character to a pairing of the two isotropic directions. The normalized average is then \(1/|R|\), including the trivial quotient case. The index hypothesis models the determinant calculation ending in (5.17), with intended values \(\delta=D(\theta)\) and \(\tau=D_T(\theta)\). The statement does not construct a lattice quotient, establish that the phase factors through it, or prove the determinant identity.
