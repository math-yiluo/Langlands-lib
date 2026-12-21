# Stability and lifting for the ordinary Shalika germ

`StableGermLaws` states the linear and topological part of the lemma of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.2, pp. 261–262. In that lemma the group is quasi-split with inner twist and the center of the germ is a semisimple stable class. Here `C` is a finite set of parameters, allowing the rational classes in that stable class. `p` assigns parameters to regular indices.

Assume `p` is continuous, stable regular evaluations of each test are continuous in their index, `StableCutoffs` holds at `C`, and the invariant local test quotient is finite-dimensional. Let `g` represent the ordinary germ in the sense of `ShalikaRepresentative`. Put $D$ equal to the space of distributions supported on `C` that annihilate the kernel of the stable test quotient.

1. For all sufficiently close geometric distributions $\delta$, stability of $\delta$ implies $g(\delta)\in D$. The neighborhood works for the entire subspace of geometric distributions over it.
2. Let `V` be an open dense set of regular indices containing the support of every row indexed in `V`. For every `S` in `nearClasses A p C` and every $\tau\in D$, there is a stable $\delta\in S$ with $g(\delta)=\tau$. One can take $\delta$ in the span of the stable regular rows indexed in `V` and in the span of the rational regular evaluations there.

The support condition on rows is the part of stable conjugacy invariance of `V` used here. The statement concerns the ordinary germ restricted to stable distributions. It presupposes the local test-space hypotheses and makes no assertion about the weighted germ recursion.
