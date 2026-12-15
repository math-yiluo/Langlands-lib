# Diagonal parameters for nonarchimedean GL

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, use a diagonal restriction in Lemma 3.1.2 and two inflations just before Proposition 4.5.2. For an Arthur parameter $\psi$ in the nonarchimedean model of `LocalGL`, the three constructions are

$$
\begin{aligned}
\texttt{diagonalL}(\psi)(w,d)&=\psi(w,d,d),\\
\texttt{diagonalD}(\psi)(w,d,a)&=\psi(w,d,d),\\
\texttt{diagonalA}(\psi)(w,d,a)&=\psi(w,a,a).
\end{aligned}
$$

Here $d$ is the Deligne coordinate and $a$ the Arthur coordinate. The first map is an L-parameter. Its Weil restriction is unchanged and therefore continuous, pointwise semisimple and bounded. Substitution of the same matrix in both SL₂ factors preserves polynomiality by renaming each variable to its pair of matrix indices. The second map inflates this restriction with trivial Arthur action, using only Deligne variables in those polynomials. The third interchanges the factors in the second. Consequently the first two are tempered in their respective senses, and swapping the third gives a tempered Arthur parameter. Precomposition keeps the same conjugating matrix, so all three constructions descend to conjugacy classes.

For a positive continuous norm $\nu$, write $t_w=\mathrm{diag}(\sqrt{\nu(w)},1/\sqrt{\nu(w)})$. The homomorphism `diagonalWeil` sends $w$ to $\psi(w,t_w,t_w)$. By direct evaluation this is the restriction of the associated homomorphism along $w\mapsto(w,t_w)$ as in Lemma 1.7.3. It is unchanged by swapping or by either inflation. On the Deligne inflation the associated homomorphism is the diagonal L-parameter, while on the Arthur inflation it factors through `diagonalWeil`. These are identities of parameters. The standard module and packet assertions of the cited results require further representation theory.
