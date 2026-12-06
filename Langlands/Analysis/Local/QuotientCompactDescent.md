# Integration in stages with a compactly supported weight

Let \(G\) be a Hausdorff, locally compact, second countable topological group with Borel measurable structure, and let \(Z\subseteq H\subseteq G\) be closed subgroups. Give \(G\), \(H\), \(Z\), the copy \(Z\cap H\) of \(Z\) inside \(H\) (`Z.subgroupOf H`), and the left quotients \(Z\backslash G\), \(H\backslash G\), \(Z\backslash H\) their Borel structures. The measures are:

- a measure \(\mu_G\) on \(G\), finite on compact sets;
- right invariant measures \(\mu_H\), \(\mu_Z\) and \(\mu_{Z\cap H}\) on \(H\), \(Z\) and \(Z\cap H\), finite on compact sets, with \(\mu_Z\) positive on nonempty open sets;
- quotient measures \(\nu_Z\) on \(Z\backslash G\), \(\nu_H\) on \(H\backslash G\) and \(\nu_{Z\cap H}\) on \(Z\backslash H\), compatible (`IsCompatible`) with \((\mu_G,\mu_Z)\), \((\mu_G,\mu_H)\) and \((\mu_H,\mu_{Z\cap H})\) respectively.

The two measures on \(Z\) agree: \(\mu_Z\) is the image of \(\mu_{Z\cap H}\) under the continuous multiplicative equivalence between `Z.subgroupOf H` and \(Z\).

`QuotientCompactDescentStatement` concerns an arbitrary subset \(K\) of \(H\backslash G\) and a continuous compactly supported real weight \(b\) on \(G\) whose \(H\)-average is one on \(K\): \(\int_H b(hg)\,d\mu_H(h)=1\) whenever \(Hg\in K\). Let \(F\) be a continuous compactly supported complex function on \(Z\backslash G\) whose nonzero locus lies in the preimage of \(K\) under the projection \(Z\backslash G\to H\backslash G\). Then

\[
\int_{Z\backslash G} F(q)\,d\nu_Z(q)
=
\int_{Z\backslash H}\int_G b(g)\,F(Zhg)\,d\mu_G(g)\,d\nu_{Z\cap H}(Zh).
\]

`quotientCompactDescent` proves it. The map \(Z\backslash H\to Z\backslash G\), \(Zh\mapsto Zh\), is a closed embedding. Therefore the product map \(G\times Z\backslash H\to G\times Z\backslash G\), \((g,Zh)\mapsto(g,Zhg)\), is also a closed embedding: it is this embedding on the second factor followed by the right shear \((g,q)\mapsto(g,qg)\), which is a homeomorphism. The function \((g,q)\mapsto b(g)F(q)\) has compact support, so its pullback \((g,Zh)\mapsto b(g)F(Zhg)\) has compact support too, and Fubini's theorem applies. For fixed \(g\), right invariance of the relative quotient measure makes the relative fiber integral \(\int_{Z\backslash H}F(Zhg)\,d\nu_{Z\cap H}(Zh)\) depend only on \(Hg\). Integration in stages identifies \(\int F\,d\nu_Z\) with the integral of this relative fiber integral over \(H\backslash G\). The relative fiber integral vanishes off \(K\), and the \(H\)-average of the weight is one on \(K\). The Weil formula for \(H\backslash G\) therefore turns the integral over \(H\backslash G\) into the integral over \(G\) of \(b(g)\) times the relative fiber integral at \(Hg\). Fubini's theorem then gives the displayed order of integration.
