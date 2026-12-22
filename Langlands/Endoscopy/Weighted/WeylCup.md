# Comparing pullbacks along a Weyl twist

This criterion is a group cohomology calculation for comparing the
pairing of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue* I, I.6.3(13), on different tori. It applies to any multiplicative
two-cocycle \(f\) on \(H\) with values in \(M\), including a cup from
`TorusCupBoundary`. It allows \(f(1,1)\ne 1\).

Let \(\rho:K\to H\) act trivially on \(M\), and let \(j:G\to H\)
induce the given \(G\)-action on \(M\). Suppose \(G\) acts on \(K\) by
\(\alpha\). Consider a second homomorphism
\(i(g)=\rho(w_g)j(g)\) for a cocycle \(w\) for this action.

`Extension` has product
\[
 (h,a)(h',a')=(hh',a\,h(a')f(h,h'))
\]
and identity \((1,f(1,1)^{-1})\). Associativity is the two-cocycle
identity. Write \([h]=(h,1)\). Given a lift \(s\) of \(\rho\) to this
monoid satisfying \([j(g)]s(k)=s(\alpha_g k)[j(g)]\), set
\((i(g),u_g)=s(w_g)[j(g)]\). Multiplying two such lifts moves the
reference lift past \(s(w_h)\) and combines the two Weyl terms into
\(s(w_{gh})\). Comparing scalars gives `Splitting.coboundary`,
\[
  \frac{f(j(g),j(h))}{f(i(g),i(h))}
       =g(u_h)u_{gh}^{-1}u_g .
\]

For a Coxeter system on \(K\), `ofSimple` constructs the lift from
elements over the simple reflections satisfying the Coxeter relations
and equivariance on generators. It uses the presentation for existence
and induction on products of simple reflections for equivariance.
`simple_equiv` reduces the latter check to a conjugacy and one scalar
equation. Verification of these hypotheses depends on the chosen cup.
