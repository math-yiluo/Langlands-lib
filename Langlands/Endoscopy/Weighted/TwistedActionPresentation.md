# Frobenius twists of a presentation by an action groupoid

Let $P$ act on $M$ and $Q$ act on $N$. An `ActionPresentation` for $\mu:P\to Q$ and $f:M\to N$ consists of equivariance, coverage of $N$ by translates of $f(M)$, and bijectivity of
$$
 \{g\in P:g x=y\}\longrightarrow\{a\in Q:a f(x)=f(y)\},\qquad g\mapsto\mu(g)
$$
for all $x,y\in M$. The transporter bijections make the functor of action groupoids fully faithful, and coverage gives essential surjectivity. This yields `equivalence`.

The application in a product presentation is to take local modifications as the family, mapping to the global space by gluing. Coverage then allows a global group translation. The result here concerns the abstract action data, with the transporter and coverage hypotheses to be established for any application.

Use the convention of `Langlands.Ngo.Counting.TwistedPoint`. Fix Frobenius automorphisms $\sigma,\tau$ of the source group and set, and $\sigma',\tau'$ of the target group and set. Assume they respect the actions and commute with $\mu,f$. A twisted object is a pair $(x,p)$ with $p\tau(x)=x$, and $g$ acts by
$$
 (x,p)\longmapsto (gx,gp\sigma(g)^{-1}).
$$
Then `project` takes $(x,p)$ to $(f(x),\mu(p))$ and is equivariant. `twisted` proves the presentation properties for this new family. The argument extends the transporter calculation of `Langlands.Ngo.Counting.FreeQuotientProof` to a family meeting each orbit.

For a twisted target object with point $u f(m)$, first act by $u^{-1}$. The resulting twist carries $f(\tau m)$ to $f(m)$, so it lifts to an arrow from $\tau m$ to $m$. This gives a twisted source object whose image translates to the original target object.

For an arrow between images lift its underlying point transporter uniquely to $g$. The translate of the first twisted object by $g$ has the point of the second and its twist has the same image under $\mu$ as the second twist. These two twists carry the same Frobenius translate to the same point, so injectivity on that transporter makes them equal. Uniqueness of $g$ follows already on the underlying points. `twistEquivalence` now gives an equivalence on twisted groupoids, with the displayed projection on objects and $\mu$ on arrows.
