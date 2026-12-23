# Inner classes of realizing isomorphisms for matrices conjugating the dual groups

`InnerRealizationDualStatement` uses the setting of [`DualIsomorphismRealizationStatement`](DualIsomorphismRealization.md). Let $F$ be a number field with $\Gamma=\mathrm{Gal}(\bar F/F)$, and let $H$ and $H'$ be quasi-split groups over $F$ with dual models $M$ and $M'$ in matrix L-groups $\mathcal G$ and $\mathcal G'$ of the same degree $n$. Let $\widehat H$ and $\widehat H'$ be the dual groups of $\mathcal G$ and $\mathcal G'$, the fibres over $1\in\Gamma$. Suppose that two matrices $x,x'$ both conjugate $\widehat H$ onto $\widehat H'$:
$$x\,\widehat H\,x^{-1}=\widehat H'=x'\,\widehat H\,x'^{-1},$$
written in Lean as: $xyx^{-1}\in\widehat H'$ exactly when $y\in\widehat H$, and the same for $x'$. Suppose also that $F$-isomorphisms $e,e':H\to H'$ realize them on maximal tori: `TorusRealization M M' e x` and `TorusRealization M M' e' x'`. The statement asserts that the following are equivalent:

* after base change to $\bar F$, $e'$ is $e$ followed by the inner automorphism `innerIso h` of $H'_{\bar F}$ for some $h\in H'(\bar F)$;
* there is $h\in\widehat H'$ such that $x'x^{-1}$ acts on $\widehat H'$ as conjugation by $h$:
$$x'x^{-1}\,y\,(x'x^{-1})^{-1}=h\,y\,h^{-1}\qquad(y\in\widehat H').$$

The matrix $x'x^{-1}$ normalizes $\widehat H'$, so the second condition says that it induces an inner automorphism of $\widehat H'$. This is the condition that `EndoscopicDatum.outKernel` (module `Langlands.Endoscopy.Data.Basic`) imposes on elements of the automorphism group `aut` of an endoscopic datum.

## Relation to `InnerRealizationStatement`

`InnerRealizationStatement` (module `Langlands.Stabilization.Elliptic.InnerRealization`) has the same conclusion under the stronger hypotheses $(x,1)\,\mathcal G\,(x,1)^{-1}=\mathcal G'=(x',1)\,\mathcal G\,(x',1)^{-1}$. A matrix $x$ with $(x,1)\,\mathcal G\,(x,1)^{-1}=\mathcal G'$ maps the fibre of $\mathcal G$ over $1$ onto the fibre of $\mathcal G'$ over $1$, so it conjugates $\widehat H$ onto $\widehat H'$. Hence `InnerRealizationDualStatement` implies `InnerRealizationStatement`.

The weaker hypotheses are the ones available when two matrix L-groups realize the same endoscopic datum. A matrix L-group is determined by its dual group and its outer Galois action only up to twisting its non-identity fibres by the centralizer of the dual group in $\mathrm{GL}_n(\mathbb C)$. For example, if $\widehat H=1$ in $\mathrm{GL}_2(\mathbb C)$, then the graph of any continuous homomorphism $\Gamma\to\mathrm{GL}_2(\mathbb C)$ has trivial dual group. So the matrices relating two such realizations conjugate the dual groups but need not conjugate one matrix L-group onto the other.

## Mathematical origin

The statement is derived from Kottwitz, *Stable trace formula: cuspidal tempered terms* (1984), §7.6, p. 631. There the bijection between isomorphisms of endoscopic triples and isomorphisms of endoscopic data is taken modulo inner automorphisms of $H_2$ on one side and modulo $\widehat H_2$ on the other. This statement compares the two kernels for realizing pairs $(e,x)$ and $(e',x')$.

The intended argument uses only the dual groups and the torus realizations. Write $\theta=e^{-1}e'$, an $F$-automorphism of $H$. By the two torus realizations, $\theta$ is realized on maximal tori by $x^{-1}x'$ up to conjugation by $\widehat H$, and $x^{-1}x'$ normalizes $\widehat H$. Over $\bar F$, an automorphism of a connected reductive group is inner exactly when it acts trivially on the based root datum after composing with an inner automorphism that restores a pinning. The kernel of $\mathrm{Aut}(H,T)\to\mathrm{Aut}(R(H,T))$ consists of the conjugations by elements of $T$ (Conrad, *Reductive group schemes* (2014), Corollary 1.5.3, p. 41). Dually, $x'x^{-1}$ induces an inner automorphism of $\widehat H'$ exactly when, after correcting it by an element of $\widehat H'$ so that it fixes a maximal torus pointwise, it acts trivially on the dual based root datum. Conjugacy of maximal tori (Conrad, Theorem 1.1.19, p. 14) and the identification of the root data by duality join the two conditions.

The module states the theorem and does not prove it.
