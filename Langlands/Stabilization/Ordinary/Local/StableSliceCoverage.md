# Passing from regular coverage to equality of the stable germ filters

`StableSliceCoverageStatement` gives a criterion for testing the support
of a stable germ on distributions obtained by stable descent. This is
a derived step for Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, III.4.3–4, pp. 362–363, and Arthur, *A stable
trace formula III*, §3, pp. 34–35. It separates the topology of the
parameters from the geometric descent formula.

Work over a nonarchimedean local field of characteristic zero. Fix a
stable slice $P$ with parameter map $\phi$ from the centralizer to the
ambient Levi. Write $E_N$ and $E_L$ for the equisingular values for the
respective Levi inclusions. The conclusions have three levels.

1. Assume that every sufficiently near regular stable row is represented
   up to an invertible scalar in any prescribed neighbourhood of the
   centralizer origin. Suppose there is one compact neighbourhood $K$
   there such that $K\cap\phi^{-1}(a)$ is finite for each $a\in E_L$.
   If $\phi^{-1}(E_L)\subseteq E_N$ locally at the origin, then
   `P.CoversNear L N` holds. Thus for each sufficiently near allowed $a$,
   regular rows near $a$ can be read arbitrarily close to a finite set
   of allowed slice parameters. The finite sets can all be taken inside
   a prescribed neighbourhood by restricting $a$ further.
2. Let $c$ realize the stable descent equations and assume rational
   germ cuts and orbit representatives over allowed values on the
   ambient Levi. If $E_N\subseteq\phi^{-1}(E_L)$ locally, then $c^*$
   sends nearby stable equisingular inputs into the stable equisingular
   subspace. This gives the support condition used in `StableGermSlice.maps`.
   It requires neither regular coverage nor finite parameter fibres.
3. Combine the two sets of hypotheses and assume the corresponding cuts
   and orbit representatives on the centralizer. The image under $c^*$
   of the stable equisingular germ filter equals the ambient filter.
   For every compatible choice of stable inputs, every target centre
   and every linear germ representative $s$, `StableGermValues` is
   equivalent to stable support over the target centre for $s(c^*\delta)$
   on the centralizer filter.

The slice, its coverage at the origin, the local conditions on $\phi$
and the rational localization data are inputs. The criterion does not
assert that every semisimple descent slice satisfies them.
