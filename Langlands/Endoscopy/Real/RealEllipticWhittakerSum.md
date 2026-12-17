# A common frame for the splitting factor and the elliptic sums

[Kaletha–Mezo, §6.9 and Lemma 6.10.5](https://arxiv.org/abs/2605.06922v1) use the generic embedding both in the twisted pairing and in the splitting invariant. The admissible isomorphism and the $a$-data in the lemma are common to the Weyl orders. This module derives a signed-coordinate version of that compatibility for $m>0$, starting from a coadjoint limit hypothesis. It works with the equal-rank epsilon convention in `EllipticCross.factor`.

## Independence of the diagonalizer

For the compact torus of the spin lattice write $\sigma$ for its real structure and $\iota$ for its embedding. For an opposition word $b$ with pinned representative $n_b$, let $c$ be the coroot correction with constant datum $-i$. The element `value` at a diagonalizer $h$ is

$$V(h)=\iota(c)n_b S(h)^{-1}h,$$

where $S$ acts by real conjugation in quasi-split coordinates. `change` commutes the torus element across the word using `EllipticDescent.transport` and `move_quasi`. It gives

$$V(h\iota(t))=\iota(\sigma(t)^{-1})V(h)\iota(t).$$

If $h$ and $g=h\iota(t)$ are diagram-fixed, then $t$ is diagram-fixed by injectivity. When $V(h)=\iota(p)$ for a splitting cycle $p$, the new cycle is $\partial t\cdot p$ where $\partial t=t/\sigma(t)$. Thus `same_class` gives a unique cycle at $g$ in the same class. For a regular imaginary diagonal, `EllipticToral.regular` puts the ratio of two diagonalizers in the torus. `at_frame` applies the calculation to the witness supplied by `EllipticVector.Trivial` and the specified diagram-fixed frame. In particular the class at that frame is one.

## The common chart

For real weights $k$ the diagonal element `initial k` uses $-i$ times the Cartan element with entries $k_i/(4m)$ on the left ordinary axes, opposite entries on the right, and zeros on the final pair. `Based` ties together the following properties of a chart $E'$, its lift $g$ and a splitting cycle $q$.

* The chart mirror is the ambient reflection and $g$ is diagram-fixed. The frame of $E'$ is the vector image of $g$.
* The differential of $E'$ is a real translate of the input functional.
* The action of the matrix of $g\cdot\mathrm{initial}(k)$ in split coordinates agrees through the basis change with `EllipticTransport.parameter` for $E'$ at the scaled weights.
* An opposition word enumerating the positive coroots gives $V(g)=\iota(q)$, and $[q]=1$.

`based` proves these assertions from `Aligned`. The matrix identity follows from `CartanDual.initial`, equivariance of the vector realization and `in_split_basis`. For an arbitrary character $\chi$ of the splitting cohomology group, `withSplitting` includes $\chi([q])^{-1}$ in every transfer factor. `with_factor` proves that the real, paired and related sums of `EllipticExpansion.Agreement` still agree with this factor included, by evaluating the character at one.

## From the limit to the sums

`of_cone` takes strictly decreasing positive natural weights $w$, a signed chart with `InCone` for its differential, a square root with the specified real structure and a real twisted element realized on a target chart with simple twisted spectrum. It assumes `Inputs` and `EllipticVector.Lemmas`, a compatible pinned vector realization with its actions, the complex covering property and an opposite Bruhat cover with the specified normalizer condition.

The proof applies `EllipticAlignment.from_cone` and `based`. The signs alternate. It corrects the orientation of the target chart by `special_target`, preserving the twisted element and its compact coordinates. Dividing by $4m$ preserves the strict inequalities. `EllipticExpansion.expansion` now applies to these charts and the weight $b=\mathrm{stableWeight}(w)-\mathrm{torusRho}(m)$. For every dual sign tuple $r$, `EllipticCross.restored` gives $b+\mathrm{shift}(r)=\mathrm{stableWeight}(w)-\rho(r)$. Sections for both sign orbits exist, and the expansion holds for every choice of them. The output frame, splitting cycle and target chart are common to all these choices.

The coadjoint limit itself, realization of the covering group and the identification of the finite formulas with representation characters are additional mathematical inputs. The calculation makes no assertion of surjectivity on real points of a spin covering.
