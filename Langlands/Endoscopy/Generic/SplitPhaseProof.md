# Computing the compact phase average

`splitPhase` proves `SplitPhaseStatement`. Write \(A(x)=ax\theta(a)^{-1}\). The aim is to obtain a first tensor factor \(v\) with \(P(v,c.f)=C.f\circ A\) and \(d\int_G v\,d\mu=1\) for \(d=\sqrt{\tau}/\sqrt{\delta}\).

Suppose \(w\) is locally constant on \(G\) and \(w(g)=\chi(r)(s)\) for \(g\in J\) with \(p(g)=(r,s)\). The auxiliary integral calculation chooses one lift in \(J\) of each element of \(R\times S\). At any \(g\in J\), summing the weight at the left translates of \(g\) by these lifts gives the sum of \(\chi(r)(s)\) over the product, by right multiplication by \(p(g)\). The character sum over \(S\) vanishes for every \(r\ne 1\) by injectivity and `Clifford.sum_character_val`. The remaining sum is \(|S|\). Each translate has the same integral over \(J\) by left invariance and is integrable by continuity and compactness. Integrating the finite sum and cancelling \(|S|\) gives \(|R|\int_J w\,d\mu=\mu(J)\).

Define the weight on the whole group by
\[
 w(g)=\mu(C.K)\,C.f\bigl(A(g\theta(g)^{-1})\bigr).
\]
It is locally constant by continuity of the twist. On \(J\) the defect \(ag\theta(ag)^{-1}\) lies in \(C.K\), so the nonzero volume cancels the normalization of \(C.f\). The remaining inverse character is exactly the prescribed pairing. Factor the twisted translate as
\[
 A(g\iota(m)\theta(g)^{-1})=
 (ag)\iota(m)(ag)^{-1}\cdot ag\theta(ag)^{-1}.
\]
The two membership and character assumptions give both the compact inclusion and the inverse character factorization in `compactFiber`. This yields the tensor identity and
\[
 \int_G v\,d\mu=\mu(J)^{-1}\int_J w\,d\mu.
\]
Since \(\delta>0\) and \(\tau=|R|^2\delta\), taking square roots gives \(d=|R|>0\). Multiplying the integral by \(d\) gives one by the average formula and positivity and finiteness of \(\mu(J)\).
