# Uniform Paley–Wiener estimates on a family of Euclidean duals

In `Langlands.Endoscopy.Archimedean.PW`, `Data E` consists of the dimensions
$n_e\le D$ and a size $d(e)\ge 0$ for each $e\in E$. A choice of real
orthonormal coordinates identifies each complexified dual with
`Parameter (P.dim e)`, with the Hermitian norm. `realPart` takes the
coordinatewise real parts and views them in the same complex space. Thus
its kernel is the imaginary dual, including in dimension zero.

For $r>0$ and $N\in\mathbb N$ put
\[
 W_{r,d,N}(w)=(1+d+\|w\|)^N\exp(-r\|\Re w\|).
\]
`P.Full r f` requires entire slices and for every $N$ a single bound
on $W_{r,d(e),N}(w)|f_e(w)|$ over **all** $e,w$. In `P.OnAxis r f`,
the slices must still be entire. For each $N,e$, `SliceBound` bounds
$W_{r,0,N}(w)|f_e(w)|$ over the whole complexified dual, with a constant
allowed to depend on $e$. Only on the imaginary dual is there a common
bound with $d(e)$ included. Taking nonnegative constants here is
equivalent to taking positive ones since one can always increase a bound.

`ImaginaryAxisBoundStatement` states a sharper estimate than the one
used in the proof of the comparison lemma in IV.1.3. Fix **one** slice,
a degree $N$, a size $d$, and $r>0$. Assume entireness and `SliceBound`
at that degree and radius. If $(1+d+\|w\|)^N |f(w)|\le C$ for imaginary
$w$, then $W_{r,d,N}(w)|f(w)|\le C$ everywhere. The constant in the
conclusion is independent of the individual slice bound. Thus applying
this statement to each slice with the same $C$ suffices for the uniform
estimate and the comparison of the seminorms.

The reason to expect this strengthening is that for a fixed $w$ one can
choose a complex linear functional $L$ of norm at most one with
$L(w)=\|w\|$. Along $u(z)=w+(z-1)\Re w$ use the holomorphic multiplier
$(1+d+L(u(z)))^N \exp(-rz\|\Re w\|)$. The slice bound controls the
product with $f(u(z))$ throughout the right half-plane, so the
Phragmén–Lindelöf principle can propagate the boundary bound to $z=1$.
This module states the estimate.

The definitions follow C. Mœglin and J.-L. Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1 (2016), IV.1.3, printed pp. 429–430,
conditions (1)–(3). Compare the lemma on p. 430 and estimate (4) on p. 431,
which allows an increase in radius and degree. The retained source is
`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
