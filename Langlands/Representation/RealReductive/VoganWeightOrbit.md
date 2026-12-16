# Descent up to symmetries of the weights

Let $E$ be a real subspace of a complex vector space $H$. The additive
map `evalRe` takes a complex linear form to the real part of its
restriction to $E$. For two finite weight families $a,b$ on $H$ let
$A,P$ be the sums of the positive parts of their respective real
evaluations. `OrbitSymmetry` describes a subgroup $W$ of linear
automorphisms of the complex dual which permutes both families with
multiplicities and for which evaluation of $wf$ on $x$ agrees in real
part with evaluation of $f$ on some $y$ in $E$ independent of $f$.

Suppose $A+P$ is positive off zero, a permutation negates $b$, and $M$
is a nonempty set of complex forms. `OrbitSymmetry.exists_bounded` uses
the descent condition of `VoganWeightBound` on the forms in $M$, allowing
the shifted form to lie in $WM$. Specifically, if the real evaluation of
$f$ minus $P/2$ is bounded above by $D(A+P)$ for $D>0$, with equality
at $x$ where $A(x)+P(x)=1$, we must be able to add to $f$ a nonempty
subset of the indexed weights of $b$ with strictly negative real
evaluations at $x$ and obtain a translate of a member of $M$. Then
some $f\in M$ has real evaluation bounded above by $P/2$ on all of $E$.

This is a consequence of `WeightCone.exists_bounded` applied to the
real evaluations of $WM$. Reindexing the sums shows that moving the
direction preserves both gauges. Moving by the inverse gives the reverse
transport, so a normalized maximum for $wf$ yields a normalized maximum
for $f$. Apply the assumed descent there and permute the chosen indices
by $w$. This gives descent for the entire orbit. Reverse transport
brings the resulting uniform bound back to a member of $M$.
