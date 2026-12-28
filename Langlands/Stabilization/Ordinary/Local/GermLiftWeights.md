# Coefficients over an elliptic centralizer parameter

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.8.2–4, pp. 411–420, sum over lifts of a barred parameter
in the descent of an individual endoscopic germ. The sum combines the
centre diagram of III.7.1 with transfer factors for rational
representatives both inside and outside the Levi.

`GermLiftWeights` records inputs for the case of equal split components.
The finite sets \(S,B,Y\) in `GermLiftWeightsStatement` index the relevant
elliptic parameters upstairs, the barred parameters, and the rational
representatives, respectively. The Levi representatives form \(L\subseteq Y\).
For the surjection \(p:S\to B\), the fibre over \(p(s)\) is parametrized
by the kernel \(Z_s\) of `project` in a `CentralizerSquare` at \(s\).
The upper and lower weights \(i_s,w_{p(s)}\) agree with its reciprocal
kernel orders `i` and `lowerWeight`. The other two factors \(e_s,c_s\)
are the reciprocal order of the kernel of `descend` and the order of
the kernel of `compare`.

Write \(a(s,y)=d(s)d(s,y)\) for the product of `d` and `factor`. Assume
it equals one for \(y\in L\). On the other representatives use the
component group map \(r:C\to N\) of III.8.3(6), modeled by a homomorphism
of abelian groups with finite \(N\). Each representative has a character
\(\tau_y\) of \(C\). If it factors through a character of \(N\), the
representative belongs to \(L\). For every \(x\in\ker r\) assume a lift
to \(Z_s\) exists. On the fibre, translation by any such lift multiplies
\(a(-,y)\) by \(\tau_y(x)\) for \(y\notin L\). These hypotheses express
the translation consequence of (5), the lifting in (7) and the
implication from local duality and Levi transfer on p. 419.

The statement gives the scalar identity
\[
 \sum_{p(s)=b}i_s e_s c_s^{-1}a(s,y)
   =\mathbf{1}_L(y)w_b
\]
and the corresponding sum against an arbitrary family of vectors
\(f(b,y)\) in a complex module. This is the coefficient calculation
needed before applying ordinary descent in III.8.4, for comparison
of the top germs in Arthur, *A stable trace formula III*, §3, pp. 30–31,
34–35. Construction of the centre diagrams, transfer factors and
component group characters from endoscopic data is a separate input.
