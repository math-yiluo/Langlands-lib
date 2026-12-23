# A uniform polynomial inverse for filtered displacement maps

`FilteredInverseStatement` states an algebraic lemma for the change of
unipotent variable used in Arthur, *The local behaviour of weighted orbital
integrals*, §3, (3.1)–(3.3) and (3.8), pp. 236–239, in the setting of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.5, pp. 194–195. It isolates the dependence of the inverse on the
conjugating matrix. The formulation over an arbitrary field and the uniformity
in the filtration are derived here from the triangular structure.

Fix a field $F$, integers $n,d\ge 0$ and a polynomial map
$p:F^n\times F^n\to F^n$. For a matrix $A$ let $L=1-A$ and
$\Delta(v)=p(-Av,v)$. Suppose $\det L\ne 0$ and there is a decreasing
filtration $W_0=F^n\supseteq\dots\supseteq W_d=0$ preserved by $L$ with
\[
  \Delta(v+s)-\Delta(v)-Ls\in W_{i+1}\qquad(s\in W_i).
\]
Then the two-sided inverse at $w$ has coordinates given by polynomials in
the entries of $A$, the single scalar $(\det L)^{-1}$ and $w$. The same
polynomials work for every such $A$ and every such filtration, with $p,n,d$
fixed. In the radical application $p$ is multiplication in exponential
coordinates and $A$ represents inverse conjugation. No group law is required
of $p$ in the statement.

To see why uniformity is possible, start with $v_0=0$ and iterate
\[
  v_{i+1}=v_i+(\det L)^{-1}\operatorname{adj}(L)(w-\Delta(v_i)).
\]
The inverse of $L$ preserves each $W_i$ by finite dimensionality. If the
residual lies in $W_i$, so does the correction, and the assumed congruence
puts the next residual in $W_{i+1}$. Thus $v_d$ is a preimage. Two preimages
differ by a vector in each $W_i$ successively, giving uniqueness. The
iteration uses the length of the filtration alone and is polynomial in the
listed variables when the reciprocal determinant is a separate variable.
