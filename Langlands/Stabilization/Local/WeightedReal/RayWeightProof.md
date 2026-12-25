# Proof of analytic extension along regular lines

`rayWeight` proves `RayWeightStatement` of
`Langlands.Stabilization.Local.WeightedReal.RayWeight`; the statement page
explains where the criterion enters the weighted characters of Waldspurger
and Mœglin–Waldspurger. The notation is that of the statement. Write
\(f(t)\) for `rayAction R a ξ c t`, that is
\[
  f(t)=\sum_{S\in\mathcal P}\theta_S(t\xi)^{-1}c_S(t),
\]
where \(\mathcal P\) is `parabolics R a`. All limits are taken as the real
variable \(t\) tends to \(0\) with \(t\neq 0\).

## Meromorphic regularity along the line

`scale` computes the chamber denominators on the line. By the definition of
`GMFamily.theta`, \(\theta_S(\Lambda)\) is the inverse Gram volume of the
simple root vectors of \(S\) times the product of the numbers
\(i\Lambda(\alpha)\) over these vectors \(\alpha\). Each factor is linear in
\(\Lambda\), so
\[
  \theta_S(t\xi)=t^{d_S}\,\theta_S(\xi),
\]
where \(d_S\) is the number of simple roots of \(S\).

`line` uses this to show that \(t\mapsto t\xi\) tends to \(0\) inside the
regular set `regular R a`. The map is continuous with value \(0\) at
\(t=0\), and for \(t\neq 0\) every \(\theta_S(t\xi)\) is the product of the
nonzero numbers \(t^{d_S}\) and \(\theta_S(\xi)\), the latter nonzero
because \(\xi\) is regular.

`meromorphic` shows that \(f\) is meromorphic at \(0\). The function
\(t\mapsto\theta_S(t\xi)\) is real analytic, being a constant multiple of a
power of \(t\). Its inverse is therefore meromorphic, the product of this
inverse with the meromorphic vector valued function \(c_S\) is
meromorphic, and so is the finite sum over \(\mathcal P\).

## Projections of the chamber sum

Fix an index \(i\). For \(t\neq 0\) close enough to zero the hypothesis on
the chamber values gives \(\ell_i c_S(t)=B_{i,S}(t\xi)\,\ell_i x\) for
every \(S\in\mathcal P\). Since \(\ell_i\) is complex linear,
\[
  \ell_i f(t)=\sum_{S\in\mathcal P}\theta_S(t\xi)^{-1}
    B_{i,S}(t\xi)\,\ell_i x
  =\Bigl(\textstyle\sum_{S}\theta_S(t\xi)^{-1}B_{i,S}(t\xi)\Bigr)\ell_i x .
\]
The operator in parentheses is `weightedSum R a (B i) (t • ξ)`. By
hypothesis `weightedSum R a (B i)` converges in operator norm to \(M_i\)
through the regular set, and by `line` the points \(t\xi\) approach zero
through that set. Evaluation at the fixed vector \(\ell_i x\) is continuous
in operator norm, so
\[
  \ell_i f(t)\longrightarrow M_i\,\ell_i x .
\]
The neighbourhood on which the chamber identity holds may depend on \(i\);
each projection is treated separately, so no uniformity in \(i\) is used.

The component maps separate vectors: if \(\ell_i y=0\) for all \(i\), then
\(\ell_i y=M_i\ell_i 0\) for all \(i\), and the graph criterion gives
\(0\in D\) and \(y=W0=0\).

## The leading coefficient

`order_nonneg` proves that the meromorphic order of \(f\) at \(0\) is
nonnegative, using only the separation of vectors by the \(\ell_i\) and the
existence of the limits of all \(\ell_i f(t)\). If the order is infinite,
\(f\) vanishes near zero and there is nothing to prove. Suppose it were a
negative integer \(n\). Then Mathlib's `meromorphicOrderAt_eq_int_iff` gives
a real analytic \(g\) with \(g(0)\neq 0\) and \(f(t)=t^n g(t)\) for
\(t\neq 0\) near zero; \(g(0)\) is the leading coefficient of \(f\). For
each \(i\),
\[
  \ell_i g(t)=t^{-n}\,\ell_i f(t)\longrightarrow 0\cdot M_i\ell_i x=0,
\]
because \(-n>0\) and \(\ell_i f(t)\) has a finite limit. On the other hand
\(\ell_i g(t)\to\ell_i g(0)\) by continuity of \(g\) and \(\ell_i\). Hence
\(\ell_i g(0)=0\) for every \(i\), so \(g(0)=0\) by separation, which is a
contradiction.

## Identification of the analytic value

Since the order is nonnegative, `MeromorphicAt.meromorphicOrderAt_nonneg_iff`
gives a real analytic \(g\) that agrees with \(f\) on a punctured
neighbourhood of zero. Then \(f(t)\to g(0)\), and by continuity of
\(\ell_i\) also \(\ell_i f(t)\to\ell_i g(0)\). Limits along the punctured
neighbourhood filter of \(0\) in \(\mathbb R\) are unique, so
\(\ell_i g(0)=M_i\ell_i x\) for every \(i\). The graph criterion applied to
the pair \((x,g(0))\) gives \(x\in D\) and \(W x=g(0)\). Thus \(g\) is the
analytic function of the conclusion: it is analytic at zero, agrees with
\(f\) off zero, takes the value \(Wx\) at zero, and \(f(t)\to Wx\).
