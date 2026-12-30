# Regular orbital integrals through a central covering

`CoverOrbitalLaws` states the two equalities of the lemma in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.3.1, p. 344, with the measure and discriminant comparisons
of pp. 343 and 345 as explicit hypotheses. The two test maps are those
of `CoverTestsLaws`. The finite representatives are for the full image
\(H=q(G^\flat(F))\) as in the decomposition on p. 345.

The groups are untwisted. The character is trivial on \(H\) and the
star character is trivial. Assume \(H\) is normal and \(V^\star\) is
invariant under star conjugation. Take regular points in the rational
charts of `SourceSpace`. Write \(a=t^\star\in V^\star\) and \(T\) for
the rational points of the neutral centralizer at the target point
\(p\), with \(Z(F)\subset T\). Put \(c_T=\#(H\backslash G(F)/T)\).

Each `Transport` hypothesis asks for a measurable map between the
actual left quotients by the neutral centralizers. It specifies the map
on representatives and requires the pushforward of the star quotient
measure to equal the restriction of the target quotient measure to
the piece \(E_u=\{Tq(x)u:x\in G^\star(F)\}\). The measures are the
ones fixed in `Source`, compatible with Haar measures by the Weil
formula. In the second formula \(Tuq(x)\) describes the same piece by
normality and centrality. Matching square roots of discriminants
refer to the moving determinants of the adjoint differentials.

1. Let \(p=q(a)\). Given the comparisons for \(x\mapsto q(x)u\), the
   compact test \(f\) supported in \(V\) and its character-weighted
   average \(\varphi\) satisfy
   \[
     c_T^{-1} I^G(p,\omega,f)=I^{G^\star}(a,\varphi).
   \]
2. Let \(p=zq(a)\). Choose regular \(b_u\in V^\star\) with
   \(q(b_u)=u^{-1}q(a)u\) for \(u\in U\). Given the comparisons at
   \(b_u\) for \(x\mapsto uq(x)\), the compact star test \(\varphi\)
   and its almost compact extension \(f\) satisfy
   \[
     c_T |U|^{-1}\sum_{u\in U}\omega(u) I^{G^\star}(b_u,\varphi)
       = I^G(p,\omega,f).
   \]
   Only values of the extension inside \(V\) enter the hypothesis.
   `acValue` uses the compact slice at the height of \(p\), as in
   II.1.6, pp. 197–198.

Both equalities use `Source.normalized`, including its vanishing
convention when the character is nontrivial on the neutral centralizer.
The result is conditional on the indicated geometric comparisons.
