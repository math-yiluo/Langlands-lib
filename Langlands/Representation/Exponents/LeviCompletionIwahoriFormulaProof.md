# Extension of the quotient formula to all Iwahori factorizations

`Langlands.Aubert.General.RepresentedParabolic.leviCompletionIwahoriFormula`
proves `LeviCompletionIwahoriFormulaStatement`. It supplies the extension
from contraction indices to arbitrary factorization indices in the
component characterization of Renard, *Représentations des groupes
réductifs p-adiques*, French edition of 9 July 2026, VI.9.7, printed
pp. 205–206 (PDF pp. 211–212). The quotient formula on the contraction
indices is a hypothesis of the statement; the proof only transports it.

## Choice of a contraction index below \(K\)

The proof realizes the opposite parabolics and their common Levi by a
cocharacter \(\chi\) and its inverse: `exists_cocharacter_parabolic_levi`
gives \(\bar P=P(\chi)\) and \(M=Z(\chi)\), the radical
\(\bar N(F)\) is the dynamic unipotent group of \(\chi\)
(`pointImage_radical_eq_dynamic`), and, from the common Levi and
\(P(F)\cap\bar P(F)=M(F)\), the radical \(N(F)\) is the dynamic
unipotent group of \(\chi^{-1}\) (`pointImage_opposite_radical_eq_dynamic`).
The theorem `dynamic_exists_central_hasOppositeIwahoriContractionBasis`
then gives an element \(g\) commuting with \(M(F)\) and an opposite
contraction basis for \((\bar N(F),M(F),N(F))\) and \(g\).

Applied to the open set \(K\), the basis gives a compact open
\(L\subseteq K\) with two Iwahori contractions: one by \(g\), in the form
the hypothesis asks for, so the quotient formula holds at \(L_M\); and
one by \(g^{-1}\), whose factorization is
\(L=(L\cap\bar N(F))(L\cap M(F))(L\cap N(F))\). The Levi index \(L_M\)
is the pullback along the actual Levi point isomorphism of the
compact open subgroup \(L\cap M(F)\) of \(M(F)\), so \(z\in L_M\) exactly
when the image of \(z\) lies in \(L\); hence \(L_M\subseteq K_M\).

## A common radical-fixed component

Since \(N(F)\) is closed in \(G(F)\) (`isClosed_pointImage_comp`), the
subgroup \(C=K\cap N(F)\) is compact. Since the completed family \(x\)
is fixed by \(N(F)\), hence by \(C\), the theorem
`cofinal_fixed_components_of_fixed` gives an index \(S\subseteq L\) whose
component \(w=x_S\) is fixed by \(C\).

## Averaging commutes with the quotient

For \(A=L\) or \(A=K\), write \(e_A\) for compact averaging and
\(q:V\to V_{\bar N}\) for the unnormalized quotient. In both cases
\(A\subseteq K\), \(A\) factors as \((A\cap\bar N(F))(A\cap M(F))(A\cap N(F))\),
and \(A_M\) is the pullback of \(A\cap M(F)\). The proof shows
\(q(e_A w)=e_{A_M}q(w)\):

- The vector \(q(e_A w)\) is fixed by \(A_M\), because \(q\) intertwines
  the action of \(M(F)\) on \(V\) with the actual Levi action on
  \(V_{\bar N}\). Applying \(e_{A_M}\) therefore leaves it unchanged.
- The linear map \(e_{A_M}\circ q\) takes the same value on every
  translate of \(w\) by \(a=\bar n\,m\,n\in A\): the right factor
  \(n\in A\cap N(F)\subseteq C\) fixes \(w\), the left factor
  \(\bar n\) disappears in \(q\), and the middle factor \(m\), the image
  of an element of \(A_M\), disappears after averaging on \(A_M\). By
  `map_averageMap_of_forall_eq`, it follows that
  \(e_{A_M}q(e_Aw)=e_{A_M}q(w)\).

## Conclusion

Since \(S\subseteq L\subseteq K\), the ambient family gives
\(x_L=e_Lw\) and \(x_K=e_Kw\), and the Levi family gives
\(y_{K_M}=e_{K_M}y_{L_M}\). Applying the formula at \(L_M\), the
identity of the previous section for \(A=L\), and absorbing the
\(L_M\)-average into the \(K_M\)-average
(`averageMap_averageMap_of_le`) gives
\(y_{K_M}=e_{K_M}q(x_L)=e_{K_M}q(w)\). The identity for \(A=K\) turns
this into \(q(e_Kw)=q(x_K)\).
