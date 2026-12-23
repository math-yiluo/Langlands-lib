# The weight on a regular finite block

Waldspurger, *La formule des traces locale tordue*, §2.7, defines the
operator family used for weighted characters. See also Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. I,
V.1.2, pp. 468–470. `RegularWeightStatement` is the finite block
construction at a fixed regular inducing parameter, with explicit
hypotheses on the two systems of operators.

Use the root set \(R\), Levi flat \(a\), parabolic chambers \(S\), and
polynomials \(\theta_S\) of `Langlands.GMFamily`. The variable
\(\Lambda\in a^*\) represents the imaginary displacement \(i\Lambda\).
Let \(H\) be a finite dimensional complex Hilbert space. On the block
under consideration write \(J_S(\Lambda):H\to K_S\) and
\(J'_S(\Lambda):K_S\to H\) for forward and reverse maps. The operator
`RegularWeight.product` is \(D_S=J'_S J_S\), so \(\mu_S=D_S^{-1}\)
where defined. `RegularWeight.RegularData` requires both systems to be
smooth on a neighborhood of zero and each \(J_S(0),D_S(0)\) to be
invertible. On the wall between adjacent chambers \(S,T\), locally near
zero, require fixed invertible maps \(A,C\) with
\[
 J_T(\Lambda)=A J_S(\Lambda),\qquad D_T(\Lambda)=D_S(\Lambda) C.
\]
These are explicit hypotheses motivated by the rank one transitions,
which depend on the transverse parameter. They allow an operator-valued
factor \(C\). The theorem does not establish these hypotheses for a
particular standard intertwining integral.

`RegularWeight.chamber` uses the ordered product
\[
 M_S(\Lambda)=D_S(0)D_S(\Lambda/2)^{-1}J_S(0)^{-1}J_S(\Lambda).
\]
The inverse of the composite occurs at the half shift. The totalized
inverses in Lean agree with actual inverses in a neighborhood of zero.
The operators \(M_S\) equal the identity at zero, are smooth near zero,
and agree on adjacent walls. The sum
\[
 \sum_S \theta_S(\Lambda)^{-1}M_S(\Lambda)
\]
has a smooth extension near zero from the common nonvanishing locus of
the denominators. Its operator norm limit there is `RegularWeight.weight`,
denoted by \(W\). For every \(U\) on \(H\), the scalar chamber functions
\(\operatorname{tr}(M_S(\Lambda)U)\) have weight
\(\operatorname{tr}(WU)\) in the sense of `HasWeight`. If \(B\) on
\(H\) and \(B'_S\) on \(K_S\) intertwine in both directions through
\(J_S,J'_S\) near zero, then \(W\) commutes with \(B\). This applies
in particular to the action of a compact group element when the block
maps intertwine those actions.
