# From Cartan patches to a uniform numerator bound

The estimate in Knapp, *Representation Theory of Semisimple Groups* (1986), p. 462, motivates the following reduction. Suppose $G$ is of inner type and ${}^0G=G$. Let $\theta$ be conjugation invariant on regular points. On each $\theta$-stable Cartan (stability here refers to the Cartan involution), assume a finite list of exponents for the local numerators at all regular $b\exp d$, with $b$ in the compact part and $d$ split. Each exponent occurring with a nonzero coefficient at that point must have nonpositive real part on $d$. The lists and choices of positive roots may depend on the Cartan. Then `exists_uniform_bound_of_cartanSliceNumerators` gives a single nonnegative upper bound for

$$\sqrt{|D(g)|}\,|\theta(g)|$$

on all regular $g$. This is an implication for functions, with no assertion of trace representability or of the rate condition for any particular representation.

## Small compact shifts

The internal definition `cartanCompactLog` restricts the ambient exponential chart at one to the compact part of a Cartan. Only its values near one are used. Select $Y$ in the Cartan subalgebra such that the fixed Lie algebra of $\operatorname{Ad}(\exp Y)$ is exactly that subalgebra, by `CartanExponentialDiscriminant`. For $k$ close to one in the compact part, let $X$ be its chart coordinate. Both $X$ and its image under this fixed adjoint map are in the injectivity neighborhood of the exponential. Their exponentials coincide because $k$ centralizes $Y$. Thus $X$ belongs to the Cartan.

Split $X=y+d$ inside the Cartan into compact and split directions by `CartanAdaptedPositiveSystem`. The summands commute. The two polar decompositions $k=\exp y\exp d=k\exp 0$ agree by injectivity of the Cartan map (Wallach, *Real Reductive Groups I*, 1988, p. 44, Lemma 2.1.5, as formalized in `CartanDecompositionProof`). Therefore $d=0$. Continuity gives an arbitrarily small norm bound on $X$. Translation now expresses every nearby compact point $b$ as $k\exp y$ with $y$ small and compact.

## Combining bounds

Apply `exists_bound_cartanSlice_patch` at each compact point. The small shifts just obtained give a neighborhood on which the same bound works for every split direction. `exists_bound_cartanSlice` uses compactness induction on the compact factor, taking the maximum of the bounds on two sets to bound their union. The polar homeomorphism of `CartanSubgroupPolar` then supplies the required factorization of each element of the Cartan subgroup.

Conjugating the adjoint difference preserves its characteristic polynomial and hence the selected coefficient defining the Weyl discriminant. Finally `exists_finset_regularCartanPart` supplies finitely many Cartans meeting all regular conjugacy classes. Summing their nonnegative bounds and using invariance of the discriminant and of $\theta$ proves the assertion.
