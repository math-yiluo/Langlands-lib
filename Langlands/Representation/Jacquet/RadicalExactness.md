# Exactness for coinvariants by a rational unipotent radical

Let $G$ be a connected reductive group over a nonarchimedean local field
$F$, $p:P\to G$ a parabolic inclusion and $r:U\to P$ its unipotent radical.
For a homomorphism $l:L\to P$, write
\[
 N=\operatorname{im}\big(U(F)\xrightarrow{p\circ r}G(F)\big),\qquad
 M=\operatorname{im}\big(L(F)\xrightarrow{p\circ l}G(F)\big).
\]
Both images are subgroups of $G(F)$, which carries `rationalPointTopology F G.X`.
The topology on $M$ is the subspace topology. For a field $k$,
`Jacquet.radicalCoinvariantsFunctor` sends a smooth $k$-representation of
$G(F)$ to its unnormalized $N$-coinvariants with the induced smooth action
of $M$. Taking $l$ to be a Levi inclusion gives the action of the rational
Levi image. Taking $l$ to be the identity gives the action of the entire
parabolic image.

## Proof of exactness

`range_le_normalizer_radical` evaluates the normality of the radical on
the identity test scheme over $F$. For $x\in L(F)$ and $y\in U(F)$,
normality supplies $z\in U(F)$ with $l(x)r(y)l(x)^{-1}=r(z)$. Applying
$p$ gives the required conjugation in $G(F)$. This proves that $M$
normalizes $N$ and allows the construction of the functor from
`smoothCoinvariantsFunctor`. The construction itself needs only a topology
on the base field, the connected reductivity of $G$ and the radical
hypothesis on $r$, besides the indicated morphisms and coefficient field.

Suppose that the characteristic of the residue field of $F$ maps to a
unit in $k$, expressed as `IsUnit ((ringChar 𝓀[F] : ℕ) : k)`.
`isAveragingCover_radical` gives a directed cover of $N$ by its compact
subgroups of invertible pro-order. Smoothness of $G$ provides the finite
type condition for `rationalPoint_isTopologicalGroup`. Applying
`smoothCoinvariantsFunctor_preservesShortExact` now proves
`radicalCoinvariantsFunctor_preservesShortExact` in the sense of
`SmoothRep.PreservesShortExact`.

`map_shortExact_radical` applies the same cover to
`map_shortExact_of_isAveragingCover` for **any** subgroup normalizing $N$.
The representations may live in different universes. Injectivity,
surjectivity and equality of image and kernel pass to the induced
`Jacquet.map` arrows, with smoothness required only of the middle term.
There is no restriction on the characteristic of $F$ beyond the local
field hypotheses, so the argument covers equal and mixed characteristic.

## Sources

G. Henniart and M.-F. Vignéras, *Representations of a reductive p-adic group
in characteristic distinct from p*, arXiv:2010.06462v3, §4, pp. 14–15,
discuss unnormalized parabolic functors and state exactness of
$N$-coinvariants on p. 15. The proof here uses the directed averaging
argument in `Langlands.Representation.Jacquet.DirectedExactness`, derived
from M.-F. Vignéras, *Représentations ℓ-modulaires d'un groupe réductif
p-adique avec ℓ ≠ p* (1996), I.4.10(a,b), printed p. 34 (PDF p. 52).
The formulation with arbitrary $l$ follows from the normalizer argument
above.
