# Component action on the opposite induction map in a fixed rank

Write $P$ for the standard parabolic attached to $K$, $Q$ for its opposite, and $i_P,i_Q,r_P,r_Q$ for normalized induction and Jacquet restriction in rational Levi coordinates. Let $D_t$ and $E_t$ be the ambient and Levi terminal functors at cuspidal rank $t$. The comparison of AGIKMS, Appendix B, Theorem B.2.3(5), and the terminal extension in §§B.4–B.5 motivate the following internal calculation.

For $t\leq |K|$, `rationalRankMate` is the morphism

$$D_t i_Q A \longrightarrow i_P E_t A$$

obtained by normalized Frobenius reciprocity from

$$r_P D_t i_Q A \xrightarrow{f_{i_Q A}^{-1}} E_t r_Q i_Q A
  \xrightarrow{E_t(\varepsilon^Q_A)} E_t A.$$

Here $f$ is `rationalRankFaceMap`. The definition uses `rationalRankFaceMap_isIso` at $i_Q A$. It assumes the global rational exactness statement, equality of lengths of the two Aubert face functors on irreducibles, and finite length and rank $t$ of $i_Q A$. Invertibility of this new induction morphism is a separate question.

For two such coefficients $A,B$ and a component transport $S$ between them, `rationalRankMate_component` gives the identity

$$i_P(E_t S)\,m_A = z\,m_B\,D_t(i_Q S),$$

where the notation on transports denotes `LeviCompatibility.induce` and `rationalRankTransport`, $m$ denotes the displayed mate and $z$ is `rationalExteriorSign`. The hypotheses include a rational face action with involutive ambient group automorphism and compatibility with the standard Levi decomposition as well as the opposite one. The transports can go between different representations. The conclusion uses `Transport.SignedSquare`, a pointwise equality on all vectors.

The proof first establishes `directMate_signedSquare` for a Levi functor acting naturally on transports. Passing to the inverse comparison preserves the sign since $z^2=1$. The opposite counit commutes with the transports, and `LeviCompatibility.transpose` preserves the scalar under normalized Frobenius reciprocity. `rationalRankTransport_square` provides the required naturality by passing to the terminal quotient. Finally `rationalRankFaceMap_component` supplies the Jacquet square, and the formula for the orientation sign as a power of $-1$ gives the square identity.
