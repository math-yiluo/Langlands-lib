# Existence and uniqueness of the canonical global rigid class

`canonicalClassStatement` proves T. Kaletha, *Global rigid inner forms and
multiplicities of discrete automorphic representations* (2018), §3.5,
Proposition 3.5.2. Fix a number field $F$, lifts $\iota$ of its places
and an admissible exhaustive tower $S$. There is a unique class in
`BandH2 ι` with the distinguished images at **every** admissible index
and the prescribed image in the degree-two quotient of the inverse-limit
adelic complex for $S$.

## Existence

Apply `Tower.exists_canonical_of_comparison`. The transition theorem
`finiteTransition` and the real fundamental class comparison give an
initial continuous cocycle $c$ with the required finite images. Choose
canonical local extensions and let $d$ be the adelic cocycle assembled
from their factor sets by Shapiro. By `finiteAdelicComparison`, the
principal image of $c$ and $d$ are related by some change $w_n$ at each
stage $n$ of $S$.

Write $p$ for transition to the preceding stage and $j$ for the
principal embedding into the first torus. The ratio $w_n/pw_{n+1}$
is a total one-cocycle. In `BandCocycle.exists_adjust_adelic`,
`limOneSurjectivity` gives global crossed homomorphisms $z_n$ and
adelic total one-cocycles $E_n$ such that
$$
\frac{w_n}{p w_{n+1}}=(jz_n,1)\frac{E_n}{p E_{n+1}}.
$$
Choose continuous cochains $b_n$ with $p b_{n+1}=z_n b_n$. Adjusting
the projections of $c$ by the coboundaries of $b_n$ yields a continuous
global cocycle with unchanged finite classes, including those off the
tower by exhaustiveness. The changes $(jb_n,1)w_n/E_n$ now agree under
transition in both coordinates. They give a single change in the
inverse-limit complex, proving equality with $[d]$ in `AdelicComplex.H2`.

## Uniqueness

`BandH2.IsCanonical.unique` applies the injective direction of the
derived-limit comparison. Two canonical classes have equal finite
images, and uniqueness of the canonical local extensions gives equal
adelic images. The finite comparison cochains may fail to agree under
transition. Their successive discrepancies are crossed homomorphisms,
and the single adelic change makes the image of their derived-limit
class trivial. By `limOneInjectivity` this class is already trivial on
the global side. Correcting the finite cochains and lifting points
successively along the surjective transitions gives one continuous
global comparison, hence equality in `BandH2 ι`.
